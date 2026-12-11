import bftsmart.tom.ServiceProxy;
import java.io.*;
import java.util.concurrent.atomic.AtomicLong;

public class BenchClient {
    static volatile boolean stop = false;
    static final AtomicLong done = new AtomicLong(), nulls = new AtomicLong();
    static long wall0, nano0;
    static long now() { return wall0 + (System.nanoTime() - nano0) / 1000; }

    static class Client extends Thread {
        final int id; final ServiceProxy proxy; final byte[] req;
        long[] st = new long[1 << 14], en = new long[1 << 14]; int[] len = new int[1 << 14]; int n = 0;
        Client(int id, int size) { super("bench-" + id); this.id = id; proxy = new ServiceProxy(id); req = new byte[size]; }
        public void run() {
            while (!stop) {
                long a = now();
                byte[] r = proxy.invokeOrdered(req);
                long b = now();
                if (n == st.length) {
                    st = java.util.Arrays.copyOf(st, 2 * n); en = java.util.Arrays.copyOf(en, 2 * n);
                    len = java.util.Arrays.copyOf(len, 2 * n);
                }
                st[n] = a; en[n] = b; len[n] = r == null ? -1 : r.length;
                if (n == 0) synchronized (System.out) { System.out.println("FIRST " + id + " " + b); System.out.flush(); }
                n++;
                done.incrementAndGet();
                if (r == null) nulls.incrementAndGet();
            }
        }
    }

    public static void main(String[] a) throws Exception {
        int first = Integer.parseInt(a[0]), threads = Integer.parseInt(a[1]), size = Integer.parseInt(a[2]);
        String out = a[3]; final long maxS = Long.parseLong(a[4]); final File stopFile = new File(a[5]);
        wall0 = System.currentTimeMillis() * 1000; nano0 = System.nanoTime();
        Client[] c = new Client[threads];
        for (int i = 0; i < threads; i++) c[i] = new Client(first + i, size);
        synchronized (System.out) { System.out.println("READY " + threads + " " + now()); System.out.flush(); }
        final long t0 = System.nanoTime();
        for (Client x : c) x.start();
        Thread mon = new Thread() { public void run() {
            long last = 0, next = System.nanoTime() + 1000000000L;
            while (true) {
                try { Thread.sleep(50); } catch (InterruptedException e) { return; }
                if (stopFile.exists() || System.nanoTime() - t0 > maxS * 1000000000L) stop = true;
                if (System.nanoTime() >= next) {
                    next += 1000000000L;
                    long d = done.get();
                    synchronized (System.out) { System.out.println("SEC " + now() / 1000000 + " " + (d - last) + " " + nulls.get()); System.out.flush(); }
                    last = d;
                }
            }
        }};
        mon.setDaemon(true); mon.start();
        while (!stop) Thread.sleep(100);
        long deadline = System.currentTimeMillis() + 45000;
        int stuck = 0;
        for (Client x : c) { x.join(Math.max(1, deadline - System.currentTimeMillis())); if (x.isAlive()) stuck++; }
        DataOutputStream o = new DataOutputStream(new BufferedOutputStream(new FileOutputStream(out), 1 << 20));
        long total = 0;
        for (Client x : c) {
            int n = x.n;
            for (int i = 0; i < n; i++) { o.writeInt(x.id); o.writeLong(x.st[i]); o.writeLong(x.en[i]); o.writeInt(x.len[i]); }
            total += n;
        }
        o.close();
        synchronized (System.out) { System.out.println("DONE ops=" + total + " nulls=" + nulls.get() + " stuck=" + stuck); System.out.flush(); }
        System.exit(0);
    }
}
