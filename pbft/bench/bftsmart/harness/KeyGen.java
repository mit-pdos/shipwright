public class KeyGen {
    public static void main(String[] a) throws Exception {
        bftsmart.tom.util.RSAKeyPairGenerator g = new bftsmart.tom.util.RSAKeyPairGenerator();
        for (int id = Integer.parseInt(a[0]); id <= Integer.parseInt(a[1]); id++)
            if (!new java.io.File("config/keys/publickey" + id).exists()) g.run(id);
    }
}
