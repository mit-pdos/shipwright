import socket, struct, sys, time, os, threading
port=int(sys.argv[1]); par=int(sys.argv[2]); dur=float(sys.argv[3]); every=float(sys.argv[4])/1000
size=1<<24
head=struct.pack('>I',size)+struct.pack('>I',size-6)+os.urandom(size-4-8192)
stats={'conns':0,'bytes':0}
def w():
    end=time.time()+dur
    while time.time()<end:
        try:
            s=socket.create_connection(('127.0.0.1',port)); s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            s.recv(32); s.sendall(head); stats['conns']+=1
            while time.time()<end:
                s.send(b'x'); stats['bytes']+=1; time.sleep(every)
        except Exception as e:
            pass
        try: s.close()
        except: pass
ts=[threading.Thread(target=w) for _ in range(par)]
[t.start() for t in ts]; [t.join() for t in ts]
print(stats)
