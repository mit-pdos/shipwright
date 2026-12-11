import socket, sys, time, os
port, secs, log = int(sys.argv[1]), float(sys.argv[2]), sys.argv[3]
t0 = time.time(); n = 0; s0 = os.path.getsize(log)
while time.time() - t0 < secs:
    try:
        s = socket.create_connection(("127.0.0.1", port), timeout=1)
        s.recv(32); s.close(); n += 1
    except OSError:
        time.sleep(0.01)
time.sleep(1.5)
grew = os.path.getsize(log) - s0
print(f"{n} connections in {secs:.0f} s ({n/secs:.0f}/s): log grew {grew} bytes ({grew/max(n,1):.0f} B a connection, {grew/secs/1024:.0f} KiB/s)")
