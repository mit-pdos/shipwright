import socket, struct, sys, time, os, threading
port=int(sys.argv[1]); size=int(sys.argv[2]); par=int(sys.argv[3]); dur=float(sys.argv[4]); rate=float(sys.argv[5])*2**20
body=struct.pack('>I',size)+struct.pack('>I',size-6)+os.urandom(size-4)
cnt=[0]; closed=[0]
def w():
    end=time.time()+dur; per=size/(rate/par)
    while time.time()<end:
        t0=time.time()
        try:
            s=socket.create_connection(('127.0.0.1',port)); s.recv(32)
            try: s.sendall(body); cnt[0]+=1
            except Exception: closed[0]+=1
            s.settimeout(30)
            try: s.recv(10)
            except Exception: pass
            s.close()
        except Exception as e: print(e)
        time.sleep(max(0, per-(time.time()-t0)))
ts=[threading.Thread(target=w) for _ in range(par)]
[t.start() for t in ts]; [t.join() for t in ts]
print("frames", cnt[0], "cut", closed[0], "MiB/s", cnt[0]*size/dur/2**20)
