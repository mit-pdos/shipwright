import socket, struct, sys, time, os, threading
port=int(sys.argv[1]); size=int(sys.argv[2]); par=int(sys.argv[3]); dur=float(sys.argv[4])
body=struct.pack('>I',size)+struct.pack('>I',size-6)+os.urandom(size-4)
cnt=[0]
def w():
    end=time.time()+dur
    while time.time()<end:
        try:
            s=socket.create_connection(('127.0.0.1',port)); s.recv(32); s.sendall(body); cnt[0]+=1
            s.settimeout(30); s.recv(10); s.close()
        except Exception as e: print(e)
ts=[threading.Thread(target=w) for _ in range(par)]
[t.start() for t in ts]; [t.join() for t in ts]
print("frames", cnt[0], "MiB/s", cnt[0]*size/dur/2**20)
