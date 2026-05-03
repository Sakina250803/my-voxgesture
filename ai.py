import cv2
import mediapipe as mp
import pyautogui
import math
import time
import numpy as np
import screen_brightness_control as sbc
from collections import deque
import customtkinter as ctk
from PIL import Image, ImageTk
import threading
import datetime
import os
import pyttsx3
import speech_recognition as sr
import webbrowser
import queue
import urllib.request
import urllib.parse
import json

# =========================
# CONFIG & OPTIMIZATION
# =========================
pyautogui.FAILSAFE = False
pyautogui.PAUSE = 0 

# CustomTkinter Appearance
ctk.set_appearance_mode("dark")
ctk.set_default_color_theme("dark-blue")

# =========================
# VOICE ASSISTANT CLASS
# =========================
class VoiceAssistant:
    def __init__(self, command_callback, status_callback):
        self.command_callback = command_callback
        self.status_callback = status_callback
        self.recognizer = sr.Recognizer()
        
        self.listening = False
        self.thread = None
        
        # Dedicated TTS Queue & Worker Thread to prevent Windows COM hanging
        self.speak_queue = queue.Queue()
        threading.Thread(target=self._tts_worker, daemon=True).start()

    def _tts_worker(self):
        # pyttsx3 MUST be initialized and run on the exact same thread
        try:
            # When running COM objects in a background thread, CoInitialize is required
            import pythoncom
            pythoncom.CoInitialize()
        except ImportError:
            pass

        try:
            engine = pyttsx3.init()
            engine.setProperty('rate', 175)
            use_fallback = False
        except Exception as e:
            print(f"pyttsx3 init failed, using VBS fallback: {e}")
            use_fallback = True

        while True:
            text = self.speak_queue.get()
            if text is None: break
            
            try:
                if use_fallback:
                    self._vbs_speak(text)
                else:
                    engine.say(text)
                    engine.runAndWait()
            except Exception as e:
                print(f"TTS Worker Error: {e}")
                self.status_callback("TTS AUDIO BUG")
                self.command_callback(f"Audio driver error: {e}")
                # Ultimate fallback
                self._vbs_speak(text)

    def _vbs_speak(self, text):
        """Bulletproof Windows TTS fallback using VBScript"""
        import tempfile
        import os
        safe_text = text.replace('"', ' ').replace('\n', ' ')
        vbs_path = os.path.join(tempfile.gettempdir(), 'vox_speak.vbs')
        with open(vbs_path, 'w', encoding='utf-8') as f:
            f.write(f'Set sapi = CreateObject("sapi.spvoice")\nsapi.Speak "{safe_text}"\n')
        os.system(f'cscript //nologo "{vbs_path}"')

    def speak(self, text):
        """Non-blocking speak by putting text into the TTS queue"""
        self.speak_queue.put(text)
        
        # Echo what voxgesture is saying back to the GUI fully
        try:
            self.status_callback(f"RESPONSE: {text}")
        except: pass

    def start_listening(self):
        if self.listening: return
        self.listening = True
        self.thread = threading.Thread(target=self._listen_loop, daemon=True)
        self.thread.start()
        self.speak("Voice assistant activated.")
        self.status_callback("Voice Active")

    def stop_listening(self):
        self.listening = False
        self.speak("Voice assistant deactivated.")
        self.status_callback("Voice Inactive")

    def _listen_loop(self):
        try:
            with sr.Microphone() as source:
                # Adjust for ambient noise once when starting
                self.recognizer.adjust_for_ambient_noise(source, duration=1)
                
                while self.listening:
                    try:
                        self.status_callback("Listening...")
                        audio = self.recognizer.listen(source, timeout=3, phrase_time_limit=5)
                        self.status_callback("Processing...")
                        
                        # Using Google Web Speech API
                        text = self.recognizer.recognize_google(audio).lower()
                        print(f"Voice Command Received: {text}")
                        
                        # Pass the recognized text back to Main Thread
                        self.command_callback(text)
                        
                    except sr.WaitTimeoutError:
                        if self.listening:
                            self.status_callback("Listening...")
                        continue
                    except sr.UnknownValueError:
                        self.status_callback("Didn't catch that.")
                    except sr.RequestError as e:
                        self.status_callback("Network Error.")
                        self.command_callback(f"Google API Error: {e}")
                        time.sleep(2)
                    except Exception as e:
                        print(f"Microphone loop exception: {e}")
                        self.status_callback("MIC DROP")
                        time.sleep(1)
        except Exception as e:
            self.status_callback("NO MIC FOUND")
            # This pushes the crash error text right to the GUI's "Last Command" label!
            self.command_callback(f"Mic Hardware Error: {e}")
            self.listening = False

# =========================
# MAIN APPLICATION CLASS
# =========================
class VoxGestureApp:
    def __init__(self, root):
        self.root = root
        self.root.title("VoxGesture - AI Control Center")
        self.root.geometry("1200x750")
        self.root.configure(bg="#0F172A")
        
        # Core Hand Tracking Setup
        self.mp_hands = mp.solutions.hands
        self.mp_draw = mp.solutions.drawing_utils
        self.screen_w, self.screen_h = pyautogui.size()

        # Data smoothing & state tracking
        self.ema_alpha = 0.4  # Exponential Moving Average smoothing factor
        self.smoothed_x, self.smoothed_y = None, None
        self.bright_history = deque(maxlen=15)
        self.click_timer = 0
        self.last_action_time = 0
        self.active_mode = "IDLE"
        
        # Deadzone logic
        self.deadzone_radius = 5  # pixels
        
        # Audio / Video Recording State
        self.is_recording = False
        self.video_writer = None
        self.output_dir = r"d:\datascience\voxgesture_media"
        if not os.path.exists(self.output_dir):
            os.makedirs(self.output_dir)

        # Voice Assistant setup
        self.voice_ai = VoiceAssistant(
            command_callback=self.handle_voice_command,
            status_callback=self.update_voice_status
        )

        self.setup_ui()

        # Concurrency & CPU friendliness variables
        self.running = True
        self.latest_frame = None
        self.latest_mode = "IDLE"
        self.frame_lock = threading.Lock()
        
        # Start background vision thread
        self.vision_thread = threading.Thread(target=self.vision_loop, daemon=True)
        self.vision_thread.start()

        # Start GUI update loop
        self.update_gui()

    def setup_ui(self):
        # Configure modern fonts
        header_font = ctk.CTkFont(family="Segoe UI", size=28, weight="bold")
        subheader_font = ctk.CTkFont(family="Segoe UI", size=16, weight="bold")
        body_font = ctk.CTkFont(family="Segoe UI", size=14)
        badge_font = ctk.CTkFont(family="Segoe UI", size=14, weight="bold")

        # MAIN GRID: Left for Video, Right for Controls
        self.root.grid_columnconfigure(0, weight=7)
        self.root.grid_columnconfigure(1, weight=3)
        self.root.grid_rowconfigure(0, weight=1)

        # ================= LEFT FRAME (VIDEO) =================
        self.video_frame = ctk.CTkFrame(self.root, corner_radius=20, fg_color="#1E293B", border_width=1, border_color="#334155")
        self.video_frame.grid(row=0, column=0, padx=(20, 10), pady=20, sticky="nsew")
        
        video_header = ctk.CTkLabel(self.video_frame, text="Live Camera Feed", font=subheader_font, text_color="#94A3B8")
        video_header.pack(pady=(15, 5))

        self.video_label = ctk.CTkLabel(self.video_frame, text="Initializing Camera System...", font=body_font)
        self.video_label.pack(expand=True, fill="both", padx=15, pady=(0, 15))

        # ================= RIGHT FRAME (CONTROLS) =================
        self.control_frame = ctk.CTkFrame(self.root, corner_radius=20, fg_color="#1E293B", border_width=1, border_color="#334155")
        self.control_frame.grid(row=0, column=1, padx=(10, 20), pady=20, sticky="nsew")

        title = ctk.CTkLabel(self.control_frame, text="VoxGesture", font=header_font, text_color="#38BDF8")
        title.pack(pady=(25, 2))
        
        subtitle = ctk.CTkLabel(self.control_frame, text="AI Assistant & Control Center", font=body_font, text_color="#94A3B8")
        subtitle.pack(pady=(0, 25))

        # --- Status Badges Section ---
        status_frame = ctk.CTkFrame(self.control_frame, fg_color="transparent")
        status_frame.pack(fill="x", padx=25, pady=5)

        self.mode_badge = ctk.CTkButton(status_frame, text="MODE: IDLE", state="disabled", 
                                        fg_color="#3B82F6", text_color="white", font=badge_font, corner_radius=12, height=38)
        self.mode_badge.pack(side="left", expand=True, fill="x", padx=(0, 5))

        self.voice_badge = ctk.CTkButton(status_frame, text="VOICE: Inactive", state="disabled", 
                                         fg_color="#475569", text_color="white", font=badge_font, corner_radius=12, height=38)
        self.voice_badge.pack(side="right", expand=True, fill="x", padx=(5, 0))

        # --- Voice Assistant Output ---
        speech_frame = ctk.CTkFrame(self.control_frame, fg_color="#0F172A", corner_radius=15, border_width=1, border_color="#334155")
        speech_frame.pack(fill="x", padx=25, pady=20)
        
        self.cmd_label = ctk.CTkLabel(speech_frame, text="Last Command: None", text_color="#64748B", font=ctk.CTkFont(size=12))
        self.cmd_label.pack(anchor="w", padx=15, pady=(10, 0))

        self.speech_label = ctk.CTkTextbox(speech_frame, height=90, fg_color="transparent", text_color="#10B981", 
                                           wrap="word", font=ctk.CTkFont(family="Consolas", size=13))
        self.speech_label.pack(padx=10, pady=(5, 10), fill="x")
        self.speech_label.insert("0.0", "Assistant response will appear here...")
        self.speech_label.configure(state="disabled")

        # --- Quick Actions ---
        actions_lbl = ctk.CTkLabel(self.control_frame, text="Quick Actions", font=subheader_font, text_color="#E2E8F0")
        actions_lbl.pack(anchor="w", padx=25, pady=(10, 10))

        self.btn_photo = ctk.CTkButton(self.control_frame, text="📸 Capture Snapshot", command=self.take_photo, 
                                       fg_color="#6366F1", hover_color="#4F46E5", font=body_font, corner_radius=10, height=45)
        self.btn_photo.pack(pady=8, padx=25, fill="x")

        self.btn_record = ctk.CTkButton(self.control_frame, text="⏺ Start Recording", command=self.toggle_recording, 
                                        fg_color="#EF4444", hover_color="#DC2626", font=body_font, corner_radius=10, height=45)
        self.btn_record.pack(pady=8, padx=25, fill="x")

        # --- Voice Control Toggle ---
        voice_lbl = ctk.CTkLabel(self.control_frame, text="System Engines", font=subheader_font, text_color="#E2E8F0")
        voice_lbl.pack(anchor="w", padx=25, pady=(20, 10))

        self.btn_voice = ctk.CTkSwitch(self.control_frame, text="Enable Voice Assistant", command=self.toggle_voice, 
                                       font=body_font, progress_color="#10B981", button_color="#F8FAFC", button_hover_color="#E2E8F0")
        self.btn_voice.pack(anchor="w", padx=25, pady=5)
        
    # ================= VOICE ASSISTANT HANDLERS =================
    def toggle_voice(self):
        if self.btn_voice.get() == 1:
            self.voice_ai.start_listening()
        else:
            self.voice_ai.stop_listening()

    def update_voice_status(self, status):
        # Handle full speech response
        if status.startswith("RESPONSE: "):
            text = status.replace("RESPONSE: ", "")
            def _update_speech():
                self.speech_label.configure(state="normal")
                self.speech_label.delete("0.0", "end")
                self.speech_label.insert("0.0", text)
                self.speech_label.configure(state="disabled")
                
                if hasattr(self, '_speech_timer') and self._speech_timer:
                    self.root.after_cancel(self._speech_timer)
                    
                def _clear():
                    self.speech_label.configure(state="normal")
                    self.speech_label.delete("0.0", "end")
                    self.speech_label.insert("0.0", "Assistant response will appear here...")
                    self.speech_label.configure(state="disabled")
                    self._speech_timer = None
                    
                self._speech_timer = self.root.after(15000, _clear)
                
            self.root.after(0, _update_speech)
            return

        # Update regular voice status UI
        color = "#10B981" if status == "Listening..." else "#475569" # Slate for inactive
        if "Active" in status or "Processing" in status: color = "#8B5CF6" # Violet
        if "BUG" in status or "DROP" in status or "ERROR" in status.upper() or "NO MIC" in status: color = "#EF4444" # Red
        
        self.root.after(0, lambda: self.voice_badge.configure(text=f"VOICE: {status}", fg_color=color))

    def handle_voice_command(self, cmd):
        self.root.after(0, lambda: self.cmd_label.configure(text=f"Last Command: {cmd}"))
        
        # Greetings & conversational
        if "hello" in cmd or "hi" in cmd:
            self.voice_ai.speak("Hello there! How can I help you?")
        elif "how are you" in cmd:
            self.voice_ai.speak("I am functioning perfectly. Thank you for asking!")
        elif "who are you" in cmd:
            self.voice_ai.speak("I am VoxGesture, your personal AI control center.")
        
        # Date & Time
        elif "time" in cmd:
            now = datetime.datetime.now().strftime("%I:%M %p")
            self.voice_ai.speak(f"The current time is {now}")
        elif "date" in cmd:
            today = datetime.datetime.now().strftime("%B %d, %Y")
            self.voice_ai.speak(f"Today's date is {today}")
        elif "day is it" in cmd or "what day" in cmd:
            day = datetime.datetime.now().strftime("%A")
            self.voice_ai.speak(f"Today is {day}")

        # System Controls (Volume, Screenshot)
        elif "volume up" in cmd:
            self.voice_ai.speak("Increasing volume")
            for _ in range(5): pyautogui.press("volumeup")
        elif "volume down" in cmd:
            self.voice_ai.speak("Decreasing volume")
            for _ in range(5): pyautogui.press("volumedown")
        elif "mute" in cmd or "unmute" in cmd:
            self.voice_ai.speak("Toggling audio mute")
            pyautogui.press("volumemute")
        elif "screenshot" in cmd:
            self.voice_ai.speak("Taking a screenshot")
            ts = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
            path = os.path.join(self.output_dir, f"screenshot_{ts}.png")
            pyautogui.screenshot(path)
            os.startfile(self.output_dir)

        # Math Calculator
        elif "calculate" in cmd or ("what is" in cmd and any(op in cmd for op in ["plus", "minus", "times", "divided by", "+", "-", "*", "/"])):
            query = cmd.replace("calculate", "").replace("what is", "").strip()
            math_expr = query.replace("plus", "+").replace("minus", "-").replace("times", "*").replace("divided by", "/").replace("x", "*")
            import re
            clean_expr = re.sub(r'[^0-9\+\-\*\/\.]', '', math_expr)
            try:
                if clean_expr:
                    result = eval(clean_expr)
                    self.voice_ai.speak(f"The answer is {result}")
                else:
                    self.voice_ai.speak("I couldn't understand the math equation.")
            except Exception:
                self.voice_ai.speak("There was an error calculating that.")

        # Web Searching
        elif "search google for" in cmd:
            query = cmd.split("search google for")[-1].strip()
            self.voice_ai.speak(f"Searching Google for {query}")
            webbrowser.open(f"https://www.google.com/search?q={urllib.parse.quote(query)}")
        elif "search youtube for" in cmd:
            query = cmd.split("search youtube for")[-1].strip()
            self.voice_ai.speak(f"Searching YouTube for {query}")
            webbrowser.open(f"https://www.youtube.com/results?search_query={urllib.parse.quote(query)}")

        # Open Apps / Web
        elif "open youtube" in cmd:
            self.voice_ai.speak("Opening YouTube")
            webbrowser.open("https://www.youtube.com")
        elif "open chrome" in cmd or "open browser" in cmd:
            self.voice_ai.speak("Opening Chrome")
            os.system("start chrome")
        elif "open vs code" in cmd or "open visual studio" in cmd or "open code" in cmd:
            self.voice_ai.speak("Opening Visual Studio Code")
            os.system("code")
        elif "open notepad" in cmd:
            self.voice_ai.speak("Opening Notepad")
            os.system("notepad")

        # Media controls
        elif "capture" in cmd or "photo" in cmd or "smile" in cmd:
            self.take_photo()
        elif "start record" in cmd or "start recording" in cmd:
            if not self.is_recording:
                self.toggle_recording()
        elif "stop record" in cmd or "stop recording" in cmd:
            if self.is_recording:
                self.toggle_recording()
        
        # System
        elif "quit" in cmd or "exit" in cmd:
            self.voice_ai.speak("Shutting down VoxGesture.")
            self.root.after(1500, self.on_closing)

        # Jokes API (Threaded)
        elif "joke" in cmd:
            def fetch_joke():
                try:
                    req = urllib.request.Request("https://official-joke-api.appspot.com/random_joke", headers={'User-Agent': 'VoxGestureBot/1.0'})
                    with urllib.request.urlopen(req, timeout=5) as response:
                        data = json.loads(response.read().decode('utf-8'))
                        self.voice_ai.speak(data['setup'])
                        time.sleep(2)
                        self.voice_ai.speak(data['punchline'])
                except Exception:
                    self.voice_ai.speak("Why do programmers prefer dark mode? Because light attracts bugs.")
            threading.Thread(target=fetch_joke, daemon=True).start()

        # Weather API (Threaded)
        elif "weather" in cmd:
            location = ""
            if "in" in cmd:
                location = cmd.split("in")[-1].strip()
                
            self.voice_ai.speak(f"Checking the weather {f'for {location}' if location else 'for your location'}...")
            
            def fetch_weather():
                try:
                    # wttr.in format=j1 gives JSON
                    url = f"https://wttr.in/{urllib.parse.quote(location)}?format=j1"
                    req = urllib.request.Request(url, headers={'User-Agent': 'VoxGestureBot/1.0'})
                    with urllib.request.urlopen(req, timeout=7) as response:
                        data = json.loads(response.read().decode('utf-8'))
                        current = data['current_condition'][0]
                        temp_c = current['temp_C']
                        desc = current['weatherDesc'][0]['value']
                        self.voice_ai.speak(f"It is currently {desc} and {temp_c} degrees Celsius.")
                except Exception as e:
                    print(f"Weather fetch error: {e}")
                    self.voice_ai.speak("I couldn't retrieve the weather data right now.")
            threading.Thread(target=fetch_weather, daemon=True).start()
            
        # General Questions (Robust Wikipedia Lookup)
        elif any(q in cmd for q in ["who is", "what is", "where is", "tell me"]):
            # Math commands should have been caught earlier, but just in case
            for q in ["who is", "what is", "where is", "tell me about", "tell me"]:
                if q in cmd:
                    query = cmd.split(q)[-1].strip()
                    break
            
            self.voice_ai.speak(f"Searching for {query}")
            
            def fetch_wiki():
                try:
                    import ssl
                    import re
                    ctx = ssl.create_default_context()
                    ctx.check_hostname = False
                    ctx.verify_mode = ssl.CERT_NONE

                    # Step 1: Use OpenSearch to auto-correct the query to a real Wikipedia article
                    search_url = f"https://en.wikipedia.org/w/api.php?action=opensearch&search={urllib.parse.quote(query)}&limit=1&format=json"
                    req1 = urllib.request.Request(search_url, headers={'User-Agent': 'VoxGestureBot/1.0'})
                    with urllib.request.urlopen(req1, context=ctx, timeout=7) as r1:
                        top_hit = json.loads(r1.read().decode('utf-8'))
                    
                    if not top_hit[1]:
                        self.voice_ai.speak(f"I couldn't find any information on {query}.")
                        return
                        
                    exact_title = top_hit[1][0]
                    
                    # Step 2: Grab the summary of the exact matched article using MediaWiki API
                    sum_url = f"https://en.wikipedia.org/w/api.php?action=query&prop=extracts&exsentences=3&explaintext=1&redirects=1&titles={urllib.parse.quote(exact_title)}&format=json"
                    
                    req2 = urllib.request.Request(sum_url, headers={'User-Agent': 'VoxGestureBot/1.0'})
                    with urllib.request.urlopen(req2, context=ctx, timeout=7) as r2:
                        data = json.loads(r2.read().decode('utf-8'))
                        pages = data.get('query', {}).get('pages', {})
                        
                        if pages:
                            page_data = list(pages.values())[0]
                            extract = page_data.get('extract', "").strip()
                            
                            if extract:
                                # CRITICAL FIX: pyttsx3/SAPI5 crashes violently on phonetic spellings & unicode
                                # Remove anything inside brackets [] and parentheses ()
                                clean_text = re.sub(r'\[.*?\]', '', extract)
                                clean_text = re.sub(r'\(.*?\)', '', clean_text)
                                # Remove all non-ascii characters
                                clean_text = re.sub(r'[^\x00-\x7F]+', ' ', clean_text)
                                # Remove multiple spaces
                                clean_text = re.sub(r'\s+', ' ', clean_text).strip()

                                # If the extract is short, speak it entirely, otherwise get the first sentence
                                if len(clean_text) < 150:
                                    sentence = clean_text
                                else:
                                    sentence = clean_text.split('. ')[0]
                                self.voice_ai.speak(sentence)
                            else:
                                self.voice_ai.speak(f"I found {exact_title}, but no summary is available.")
                        else:
                            self.voice_ai.speak(f"I couldn't retrieve details for {exact_title}.")
                except Exception as e:
                    print(f"Wiki lookup error: {e}")
                    self.voice_ai.speak("I ran into an internet error searching for that.")
            
            threading.Thread(target=fetch_wiki, daemon=True).start()
            
        # Catch-all fallback
        else:
            self.voice_ai.speak(f"I heard you say '{cmd}', but I do not know how to do that.")

    # ================= MEDIA HANDLERS =================
    def take_photo(self):
        with self.frame_lock:
            frame = self.latest_frame
            
        if frame is not None:
            ts = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
            path = os.path.join(self.output_dir, f"capture_{ts}.jpg")
            cv2.imwrite(path, frame)
            self.voice_ai.speak("Image saved successfully to your media folder.")
            print(f"Saved: {path}")
            # Automatically open the folder to show the user
            os.startfile(self.output_dir)

    def toggle_recording(self):
        self.is_recording = not self.is_recording
        if self.is_recording:
            ts = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
            path = os.path.join(self.output_dir, f"record_{ts}.mp4")
            fourcc = cv2.VideoWriter_fourcc(*'mp4v')
            # Camera res is set to 640x480
            self.video_writer = cv2.VideoWriter(path, fourcc, 20.0, (640, 480))
            self.btn_record.configure(text="⏹ Stop Recording", fg_color="#264353")
            self.voice_ai.speak("Video recording has started.")
        else:
            if self.video_writer:
                self.video_writer.release()
                self.video_writer = None
            self.btn_record.configure(text="⏺ Start Recording", fg_color="#EF4444")
            self.voice_ai.speak("Recording stopped. Video saved to your media folder.")
            # Automatically open the folder
            os.startfile(self.output_dir)

    # ================= HAND TRACKING & UI RENDER =================
    def get_fingers(self, lm):
        fingers = []
        # Thumb
        fingers.append(1 if lm[4].x < lm[3].x else 0)
        # 4 Fingers
        tips = [8, 12, 16, 20]
        pips = [6, 10, 14, 18]
        for tip, pip in zip(tips, pips):
            fingers.append(1 if lm[tip].y < lm[pip].y else 0)
        return fingers

    def get_mode(self, f):
        if f == [0,0,0,0,0]: return "IDLE"
        if f == [1,1,1,1,1]: return "MOUSE"
        if f == [0,1,1,0,0]: return "BRIGHTNESS"
        if f[0] == 1 and f[1] == 1 and sum(f[2:]) == 0: return "VOLUME"
        if f == [0,1,0,0,0]: return "SCROLL"
        if f == [1,1,0,0,1]: return "ALT_TAB"
        if f == [0,1,1,1,0]: return "MEDIA"
        return "MOUSE"

    def vision_loop(self):
        """Background thread to process video and mediapipe logic (CPU Friendly)"""
        cap = cv2.VideoCapture(0)
        # Video resolution
        cap.set(cv2.CAP_PROP_FRAME_WIDTH, 640)
        cap.set(cv2.CAP_PROP_FRAME_HEIGHT, 480)

        # Create MediaPipe Hands instance in this thread
        with self.mp_hands.Hands(max_num_hands=1, min_detection_confidence=0.8, min_tracking_confidence=0.8) as hands:
            while self.running:
                start_time = time.time()
                
                success, frame = cap.read()
                if not success:
                    time.sleep(0.01)
                    continue

                frame = cv2.flip(frame, 1)
                h, w, _ = frame.shape
                rgb = cv2.cvtColor(frame, cv2.COLOR_BGR2RGB)
                result = hands.process(rgb)

                mode = "IDLE"

                if result.multi_hand_landmarks:
                    for handLms in result.multi_hand_landmarks:
                        lm = handLms.landmark
                        f = self.get_fingers(lm)
                        mode = self.get_mode(f)
                        
                        # Draw cool custom landmarks instead of default
                        self.mp_draw.draw_landmarks(
                            frame, handLms, self.mp_hands.HAND_CONNECTIONS,
                            self.mp_draw.DrawingSpec(color=(0,255,255), thickness=2, circle_radius=3),
                            self.mp_draw.DrawingSpec(color=(255,0,255), thickness=2, circle_radius=2)
                        )

                        # ================= ACTIONS =================
                        # 1. Smoothed Mouse Coordinates (EMA Filter)
                        raw_x = np.interp(lm[8].x, [0.15, 0.85], [0, self.screen_w])
                        raw_y = np.interp(lm[8].y, [0.15, 0.85], [0, self.screen_h])

                        if self.smoothed_x is None:
                            self.smoothed_x, self.smoothed_y = raw_x, raw_y
                        else:
                            self.smoothed_x = (self.ema_alpha * raw_x) + ((1 - self.ema_alpha) * self.smoothed_x)
                            self.smoothed_y = (self.ema_alpha * raw_y) + ((1 - self.ema_alpha) * self.smoothed_y)

                        # Apply deadzone
                        current_mouse_x, current_mouse_y = pyautogui.position()
                        dist_moved = math.hypot(self.smoothed_x - current_mouse_x, self.smoothed_y - current_mouse_y)

                        if mode == "MOUSE":
                            # Calculate pinch distance (Thumb to index)
                            dist_pinch = math.hypot(lm[8].x - lm[4].x, lm[8].y - lm[4].y)

                            # Only move cursor if NOT pinching. This stabilizes the cursor right before the click!
                            if dist_moved > self.deadzone_radius and dist_pinch > 0.06:
                                pyautogui.moveTo(self.smoothed_x, self.smoothed_y, _pause=False)
                            
                            # Click detection
                            if dist_pinch <= 0.06 and time.time() - self.click_timer > 0.3:
                                pyautogui.click()
                                self.click_timer = time.time()
                                cv2.circle(frame, (int(lm[8].x * w), int(lm[8].y * h)), 15, (0, 255, 0), cv2.FILLED)

                        elif mode == "BRIGHTNESS":
                            val = np.interp(lm[8].y, [0.2, 0.8], [100, 0])
                            self.bright_history.append(val)
                            avg_bright = sum(self.bright_history) / len(self.bright_history)
                            sbc.set_brightness(int(avg_bright))
                            # Visual feedback bar
                            cv2.rectangle(frame, (50, int(np.interp(avg_bright, [0, 100], [400, 100]))), (80, 400), (0,255,255), cv2.FILLED)

                        elif mode == "VOLUME":
                            dist = math.hypot(lm[8].x - lm[4].x, lm[8].y - lm[4].y)
                            if dist > 0.15: pyautogui.press("volumeup")
                            elif dist < 0.08: pyautogui.press("volumedown")

                        elif mode == "SCROLL":
                            scroll_amt = int((lm[8].y - 0.5) * -40)
                            if abs(scroll_amt) > 5: pyautogui.scroll(scroll_amt)

                        elif mode == "ALT_TAB":
                            if time.time() - self.last_action_time > 1.0:
                                pyautogui.hotkey('alt', 'tab')
                                self.last_action_time = time.time()

                        elif mode == "MEDIA":
                            if time.time() - self.last_action_time > 1.2:
                                pyautogui.press("playpause")
                                self.last_action_time = time.time()

                # Recording logic
                if self.is_recording:
                    cv2.circle(frame, (30, 30), 10, (0, 0, 255), cv2.FILLED)
                    cv2.putText(frame, "REC", (50, 35), cv2.FONT_HERSHEY_SIMPLEX, 0.8, (0, 0, 255), 2)
                    if self.video_writer:
                        self.video_writer.write(frame) # Write the original frame to video

                # Safely share frame and mode with main thread
                with self.frame_lock:
                    self.latest_frame = frame.copy()
                    self.latest_mode = mode
                
                # Dynamic sleep to cap at ~30 FPS and be CPU friendly
                elapsed = time.time() - start_time
                sleep_time = max(0, (1.0 / 30.0) - elapsed)
                time.sleep(sleep_time)
                
        cap.release()

    def update_gui(self):
        """Update the GUI periodically from the main thread"""
        frame = None
        mode = "IDLE"
        
        with self.frame_lock:
            if self.latest_frame is not None:
                frame = self.latest_frame.copy()
            mode = self.latest_mode
            
        if frame is not None:
            # Update Mode GUI state
            if self.active_mode != mode:
                self.active_mode = mode
                mode_color = "#3B82F6" if mode == "IDLE" else "#10B981" # Blue / Emerald
                if mode == "MOUSE": mode_color = "#8B5CF6" # Violet
                elif mode == "SCROLL": mode_color = "#F59E0B" # Amber
                elif mode == "BRIGHTNESS": mode_color = "#FACC15" # Yellow
                elif mode == "VOLUME": mode_color = "#06B6D4" # Cyan
                elif mode == "MEDIA": mode_color = "#EC4899" # Pink
                elif mode == "ALT_TAB": mode_color = "#6366F1" # Indigo
                self.mode_badge.configure(text=f"MODE: {mode}", fg_color=mode_color)

            # Convert image to Tkinter-compatible PIL Image
            img = Image.fromarray(cv2.cvtColor(frame, cv2.COLOR_BGR2RGB))
            img = img.resize((640, 480), Image.Resampling.LANCZOS)
            imgtk = ctk.CTkImage(light_image=img, dark_image=img, size=(640, 480))
            
            # Since video_label doesn't explicitly delete the old image, it can leak. 
            # Storing the reference in self.video_label.imgtk is correct.
            self.video_label.imgtk = imgtk
            self.video_label.configure(image=imgtk, text="")
        
        # Schedule next update at roughly 30 FPS (~33ms)
        self.root.after(33, self.update_gui)

    def on_closing(self):
        self.running = False
        self.voice_ai.stop_listening()
        if self.is_recording and self.video_writer:
            self.video_writer.release()
        self.root.destroy()

if __name__ == "__main__":
    root = ctk.CTk()
    app = VoxGestureApp(root)
    root.protocol("WM_DELETE_WINDOW", app.on_closing)
    root.mainloop()


