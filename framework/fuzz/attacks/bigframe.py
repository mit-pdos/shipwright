import socket, struct, sys, time, os
port=int(sys.argv[1]); size=int(sys.argv[2]); n=int(sys.argv[3]) if len(sys.argv)>3 else 1
for k in range(n):
    s=socket.create_connection(('127.0.0.1',port))
    nonce=b''
    while len(nonce)<32: nonce+=s.recv(32-len(nonce))
    body=struct.pack('>I',size-6)+os.urandom(size-4)
    t=time.time()
    s.sendall(struct.pack('>I',size)+body)
    t1=time.time()
    s.settimeout(60)
    try:
        r=s.recv(10)
    except Exception as e: r=e
    print(f"size={size} sent in {t1-t:.2f}s, closed by node after {time.time()-t:.2f}s ({r!r})", flush=True)
    s.close()
