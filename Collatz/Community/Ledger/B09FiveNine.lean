import Collatz.Community.Ledger.B09QuarterRay
import Collatz.Community.Ledger.B09Reentry
import Collatz.Community.Ledger.B09DescentClock

/-! An affine cover with two possible starting labels. Each leaf
reaches the earlier interval or the upper companion 2w+1.
Both coefficients of the budget vary with the parameter.
Use the path interpreter from B09DescentCore. -/
namespace CollatzConjecture.B09Binary
open B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 40000

def afford (H c : Form) : Bool :=
  decide ((c.1%144=91 ∧ c.2%144=0 ∨
      (c.1%288=244 ∨ c.1%288=82) ∧ c.2%288=0) ∧
    c.1<H.1 ∧ c.2≤H.2)

def start (w : Form) (near : Bool) : Form :=
  if near then (w.1-1,w.2) else w

def good (H w y : Form) : Bool :=
  decide (y=(2*w.1+1,2*w.2) ∨ (0<y.1 ∧ 2048*y.1<H.1 ∧ 2048*y.2≤H.2))

def leaf (H w : Form) (near : Bool) (l : ℕ) : Bool :=
  match follow (afford H) (start w near) (unpack 1024 l) with
  | some y => good H w y
  | none => false

def child (x : Form) (i : ℕ) : Form := (x.1+x.2*i,2*x.2)

inductive Tree where
  | out (l : ℕ)
  | near (l : ℕ)
  | pair (a b : Tree)

def check : Tree → Form → Form → Bool
  | .out l,H,w => leaf H w false l
  | .near l,H,w => leaf H w true l
  | .pair a b,H,w =>
      check a (child H 0) (child w 0) && check b (child H 1) (child w 1)

def Result (P : ℕ → Prop) (H w : ℕ) :=
  Paid P H → (P (2*w+1) ↔ P 1) → (P w ↔ P 1) ∨ (P (w-1) ↔ P 1)

theorem value_child (x : Form) (i t : ℕ) :
    value (child x i) t = value x (i+2*t) := by
  unfold value child
  dsimp
  ring

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))

private theorem gate_ok' {H : Form} {t : ℕ} (paid : Paid P (value H t))
    (c : Form) (p : 0<value c t) (_ : value c t%9=1) (f : afford H c=true) :
    P (value c t) ↔ P (9*value c t-1) := by
  simp only [afford,decide_eq_true_eq] at f
  apply paid _ p
  · rcases f.1 with ⟨a,b⟩ | ⟨a|a,b⟩
    · exact Or.inl (test_mod _ _ _ _ _ a b)
    · exact Or.inr (Or.inl (test_mod _ _ _ _ _ a b))
    · exact Or.inr (Or.inr (test_mod _ _ _ _ _ a b))
  · exact Nat.add_lt_add_of_lt_of_le f.2.1 (Nat.mul_le_mul_right _ f.2.2)

include inv in
private theorem certify {H w : Form} (pos : 0<w.1) {near : Bool} {l : ℕ}
    (ok : leaf H w near l=true) (t : ℕ) : Result P (value H t) (value w t) := by
  intro paid upper
  unfold leaf at ok
  split at ok
  · rename_i y e
    have path := walk_label inv (gate_ok' paid) _ _ _ e
    have valid : P (value y t) ↔ P 1 := by
      simp only [good,decide_eq_true_eq] at ok
      rcases ok with rfl|⟨a,b,c⟩
      · rw [show value (2*w.1+1,2*w.2) t=2*value w t+1 by unfold value;dsimp;ring]
        exact upper
      · apply interval inv paid (Nat.add_pos_left a _)
        unfold value
        rw [Nat.mul_add,←Nat.mul_assoc 2048 y.2]
        exact Nat.add_lt_add_of_lt_of_le b (Nat.mul_le_mul_right _ c)
    have q := path.trans valid
    cases near
    · exact Or.inl q
    · rw [show value (start w true) t=value w t-1 by
           simp only [start,ite_true,value];omega] at q
      exact Or.inr q
  · contradiction

include inv in
theorem sound : ∀ (c : Tree) (H w : Form), 0<w.1 → check c H w=true →
    ∀ t, Result P (value H t) (value w t)
  | .out l,_,_,pos,h,t => certify inv pos (near:=false) (l:=l) h t
  | .near l,_,_,pos,h,t => certify inv pos (near:=true) (l:=l) h t
  | .pair a b,H,w,pos,h,t => by
    simp only [check,Bool.and_eq_true] at h
    rcases Nat.mod_two_eq_zero_or_one t with e|e
    · have s := sound a (child H 0) (child w 0) (Nat.add_pos_left pos _) h.1 (t/2)
      rw [value_child,value_child,show 0+2*(t/2)=t by omega] at s
      exact s
    · have s := sound b (child H 1) (child w 1) (Nat.add_pos_left pos _) h.2 (t/2)
      rw [value_child,value_child,show 1+2*(t/2)=t by omega] at s
      exact s

#print axioms sound
end CollatzConjecture.B09Binary

namespace CollatzConjecture.B09FiveNineData
open B09Binary
set_option maxHeartbeats 14000000
set_option maxRecDepth 46000
set_option autoImplicit false

def paths : Tree :=
  (.pair (.pair (.out 0x8403c)
     (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.near 0x1bba390615f1334c8d5fe1b05eac5b60f57dcc6070623cf3b0d1780add674c87144672a0d4f272a9be2262780d9a54)
     (.near 0x578555cb6d102bb3fca63ac48861e93eaecb8bcb1610d01b4011aa4f9a7df0bb452b55533a4121f4a3ddb9f8a17f6b339c37b07ed9a07104e74c69d41f86c53bccd91260213af8f62a9cbb02141815cd535a3aff2ffaa84238b8b85a93)
    ) (.pair (.out 0x28bd05dcdc7dfbf33374c52356d27927f88cb5179dd105c613ba576c7e22bb8214a61d3366af2c144)
     (.out 0x67dc5922c6)
    )) (.pair (.pair (.pair (.pair (.pair (.out 0x4fa051e11e54af4766af22206c25e80f654bc14311f64537)
     (.out 0x1d4bf4519f9385082e065e8ca75add639d4e5d66985daa2da2aab29770232a630197bed8d5896b0dd34be68659eb414a282f9c429a6d1d4adda6f8a)
    ) (.out 0xcfb92284bf2e5c9e6a5f9db998475e2f933eb8b685097dce0d91403894e3498afb063485d7eaf291676aea6eeb49ef337fa021e52b2d88f107e11748faa0ceeaeb3eff2843411b62db46bc93)
    ) (.pair (.pair (.out 0x2ab77153a2315a260fc8b2bf30d78cf5ca29cf643721a2779f5b169735e6dffb9eaa00057ad5d)
     (.pair (.out 0x1b5c3bea139983c89c0f852ebe5797a51ce165caf3c3f7f9e8c2a0)
     (.near 0x25a62120da8786aba0063cc9a4c8d038983a139d9b93950c187f2dffe553456161d079fb042a0076471d71a27186f9c1f5f81fa69670bc1540d55e2b170b7c72e36866a0)
    )) (.pair (.pair (.out 0x1301c3f7b22f23f09098ed8a41a5e4e67924e132e4187989cfe23aee18bfc81873b9294a77b50fbedc40f909c2255149d1962b703bf0ebe221ec0629b897d186d)
     (.pair (.out 0x2eace9ff05d783feca48684831037e4c02d692e824baa10be6b)
     (.out 0x47c5c8b3b42f4592cb8c870959613c0dd0)
    )) (.out 0x27c26f9b6897dfba525c4d308625a9071b2f015aef76d1147098cd4ad47f81139a0c300d9e53f86dd4cb76df3b0926c8db6da67cdd43b73622821574f7f979946f205f7c9de3e605e94b42d9e2)
    ))) (.pair (.pair (.out 0x2fd0ca4ed5c201965f)
     (.pair (.pair (.near 0x4f9c7e0d28d213b10b96e599852b6b14a395ecdbbfcc2d7e2b2678f4a911571765c8b4fc14ad850bab5a61e6)
     (.near 0x1e12ac441939a99d5ac3f72e95827f2c407b65e1ce0b0683e9da1d280765454deaf360c8f219dc0bdf5f40ce5d01efa09d80f344b1ea48a73a85edc56456044d7497575ff60cb8b86096d3d12082b1c64bd46a36474f59c0640feb340beb7b57)
    ) (.pair (.out 0x1b5c3bea139983c89c0f8464aa193f4a6ff46793e7a2c2fdad6b74)
     (.out 0x7543a5f38f20ab8d73371fae127ffeeaeb8c5e5ba5e7b1bb8b52441e4012d232cd5cd37fc8e396368ca8d03e0fa77c27d32c858e0e46879c740f424b6b95b430354a01062f047753e3c818520b222b9891bcb794478f33ec1c82c9344926)
    ))) (.pair (.near 0xa06941f6839d563d6380b9547a703096166a8b01afd145fe8bf7ff43a2ff8fa165eedc6c9621081fcf2ceafbf5ba4754e37c20f25c)
     (.out 0x2eace9ff107bb4fecd080669b3f82291c35686c11cd1ed3687c)
    ))) (.pair (.pair (.out 0x14b1cc84ea500272d81d380f6c4095be5474c419c6f3d8933ee91bd407e3ff3cd6736d0345133350478498c4f655)
     (.out 0x118643db6375591f34a96c1430b3092)
    ) (.pair (.pair (.pair (.pair (.pair (.out 0x605854afcc6da08b712b579a623565c32e82)
     (.out 0x10e07e677974129823ddd505a9a231fb78bca46403aea595f80219e8cfaf0ba7)
    ) (.pair (.pair (.out 0x33af831ce3f378f1edd75c615780b91221c1b7724b46db1b4787611c46ce739de)
     (.out 0x1270e835a620fbbab0a94bc49dee927cd6df91)
    ) (.near 0x127bf515ba032baa37b964c1a73c2f2345c46b8514ae73fe6ed7ffa89590d760f2f6ec77221e10cf681b72808684e803edf9761839875f1b00f91bb118a2d4c5952739ab9101775ab1be5b5b7b93278b115b7c4f5da9e6604e608025c338e38)
    )) (.pair (.out 0x1f75a8b6ca96bc426e1899fd5de7e615f89)
     (.out 0x582c60270cd15bebd581bc327b792eed90e93b82aff8ee29a1f5404e0a7236)
    )) (.pair (.out 0xa45c426c9fcf98ddace9050e7b6b6384a)
     (.out 0x1cca9255e4d6a5da1178bad703bf148c44374273d0f8779034c89720e564f)
    )) (.pair (.out 0x966b79ea8c37a12f6081336890f5f869e1c7e30443c3bf06498dd12700e)
     (.out 0x35ab2fcfe09760ef9146dcd196c99501)
    ))))) (.pair (.pair (.out 0x53ca777cdc0623883a325429c59b13490a44a40d053cab8211b5c29)
     (.out 0x1de55ec1a62730ef2f4d0c22f146)
    ) (.pair (.out 0x4bab29d1919b99b03417d1850a04181af337caa56)
     (.out 0xa06941f6839d563d6380b95e1b4559944110bd1b5e27f1b78c8412ce44c55900c711547764c71ebba2ff8786902199f884284bbf15)
    ))) (.pair (.pair (.near 0x2cf36432794248da9bc4ec214048adc9f642183221f9b30cd21d20f0218d571d17cf8ad849fca56228fe)
     (.near 0x954e8338b4160acba04b74244eb32fdd56f95c83eea0410206ba71c366e071d74e043199d14e97f7b59001a8273bad2db73a6eaa8d98e7308fcf3b85cec91fda4df9cdf0c7fd3a61490acfb8e66b453ba4bb408dac9abf1b9703e07)
    ) (.pair (.out 0x587cf6e20f35d087c1a71ed406bce01425fb1cfa50bf0e2db869cee8737f6b3e80602babf)
     (.pair (.near 0x1c94071dda783810f9ae713af3104c295da5bab540acac716349afc666b0f5ca35eecd7e71100b1669c090512f826c25c0122f2ea51a44404b86aa649c947f18ca611dac24e914cb6ee48bcc027e36b89563fb031e93f149be038c7e6)
     (.near 0xcb01696af17da5d224a62f90aaf85e525e52a9132c708c0f3e2c2420aba61ccba774dc04486a3f90dcd23508ad6b2de9a49f63c6e890ccd5d77ac9d)
    )))) (.pair (.pair (.out 0x33004fc3b15c575174ca43d5a)
     (.out 0x36638cfd454beedfab5f371017daf8abac6a970691f01e6d3ad1529ffab5d969b0f3e980)
    ) (.pair (.pair (.out 0x9c30f4474f2acb6975dd4f5409)
     (.out 0x2a26a50426b5d8c73f53a80634d69f560f4e8)
    ) (.pair (.near 0x3ddaab4e62fbe871901f4c8ce08cbd43172d8f295fb2f3306e4c0ec4e3f256ce8c015bdea22c058d6489fb19551823ae955a3bb392320435746a5f7410b1b4e416190048332b1890cbea1e76380b994e372ac1)
     (.pair (.out 0x1de55ec1a62730ef2f90b93fdfd2)
     (.out 0x8116595cb68ce7e231f0329301d1492b640009)
    ))))) (.pair (.pair (.pair (.near 0x29b0b004a0e6b4e1635367145beebb5d69a33ac1cc0d163b648726d99de0f417ea779a23682ed201755b7a0ef3ce6d8fe34ab4407b066d554803b660c14837554739f17a06618f50b32b4d)
     (.near 0x30c0d2081101f91378426f111479343360516c9391d64978d32d34d21724b77552f1b227c6f5177fe7b1a2800ccf915d4b80cb51d031ed731f48e46a62de687460b8d50140d46635eb3203a2e89ea10f39156aae3679f012de47da)
    ) (.pair (.near 0x50e2354c1f261c6d38133830e0b89dbd432ea595ce7985a89e6e40cc19d93fdd32c4b33fcae5b28568ea64c02da59d7a7b09e8ac470a7bec2c0590cbbaa0961a51f29363a300cbc07778ebd26740907a2d5ae01aecebe5cc40984b583d78bea973897ea468bf7dfe3d544ba1777be28bbfd26d3fef4d2ccab)
     (.pair (.near 0x7fad1b0e2cc289f2402f6bae598b1dce1383e3f180e81415e3dde6fa7380eb893e0e480c6f0f6324776825cdcaa82f88d6fa6ea7a704a1dee601a1488d2b849f148e0adf76c02695cc586de)
     (.near 0x954e8338b4160acba04b74244eb32fdd56f95c83eea0410206ba71c366e071d74e043199d14e97f7b59001a8273bad2db73a6eaa8d98e7308fcf3b85cec91fe49d63d063ec8f52f374f0831253bf0b66dba6c984ca4ed589ccbeed3)
    ))) (.pair (.near 0xfeb5eb4443f568e31b7a6e10175f1b2bc2f7c45157f70cea2ff1678d8896079e6d6c2028a1bc8fabe980b43ef4900720e3481157d739173f551455c352e8025d88a445ee69346b0ef8ba4e68b184bbad0efc4fb887c0cfa5aedb)
     (.near 0xd9cf58e929479c1c264605a3d5da072180b80e676dfb3aae75b26cee52f54edafd3763fce6d543f2b8b9591f191c5bbe8843f38837a7d2e915b003e0b63bcfafb2d68c1d10c5dcea0b86)
    )))) (.pair (.pair (.pair (.pair (.pair (.pair (.near 0x954e8338b4160acba04b74244eb32fdd56f95c83eea0410206ba71c366e071d74e043199d14e97f7b59001a8273bad2db73a6eaa8d98e7308fcf3b85cec921ddd09f3f4f167968301d42d4b651b382e91c419c562cc88113cc1063f)
     (.pair (.pair (.pair (.out 0xfcb9d52ea94164d2)
     (.near 0x39e3e72b5c5e65c2234a56f10bcb1a40826bd58858f1a728cecfaea2d9f3ff406a0e8f3ec7105504c71b791c26171e62f04ac6e868ddbd4825a936e)
    ) (.pair (.pair (.near 0xb149f3fb7cf281cfec7dbb8afe954d999625827da17bd55f5778ad85e805b3f11ef7988336bcf26e5cd156b6b0af38af3284d666d65bb9391f029d7d)
     (.out 0x305f91cf8ad5542d89)
    ) (.pair (.pair (.out 0x9424ae8c4d9e3bf99ea)
     (.near 0x21ef27b351c8dd52c0ba4e91f305e99f33042d630aab7cea8e7f4c1ad4bfee5e7c141462704e98049ec6fca6880f08b2d2ffbb6dae132cf26d3208c546)
    ) (.near 0x7ee6fe1b6beb895c11b04b45d750a7538556fe49628de5bd6f648dd52d5b39903103436fb825a998aa6ee5533c73a4d700df23e0464b5f678fdf6504f58ae11bb2f16cdf5178d32ff26fbf2e61592414424b48606)
    ))) (.pair (.out 0x5285d298bb60ea1)
     (.near 0x12e726e496ff984c6a416c4d3115cdbdca6a50a29d72a95298d75b0f128f493e54e4c3191aa0b4c47b9b948cd26534ad2ddb0305454d1f4a3b6d55)
    ))) (.pair (.pair (.near 0x1c94071dda783810f9ae713af3104c295da5bab540acac716349afc666b0f5ca35eecd7e71100b1669c090512f826c25c0122f2ea51a44404b86aa649c947f7b7662b9561318ccf147c49fbe0a17f6100602383003cfb4cab1e175afe)
     (.pair (.near 0x9ea85b12d0e2c65b3c2fabb184fd637ea2dab930b21c01b79d035c039992701268e574bd8df74421409f104a83bb17e2e8f8373c26bcf0ed55949325afbc4d0bd789344469d5aa2f1f271d4b05e2ce0a6969df9c7a8740302fa44f88b949d1706f74ddb1708c5af8b43f6a64de7)
     (.out 0x2eaa6d19a05aba5a5640c8580c2d1fef0d32d7a4bb97eaf9fd8)
    )) (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.pair (.out 0x32e744cd2cfce58b719462210)
     (.out 0x157d116aa651170a2d13bb737da06e40b50e3c0315ce0e3472bc8c23399)
    ) (.pair (.pair (.out 0x41cf05569d58568f2a0c6e11b0bb51a62a7b97c972c70ec83298598385b8)
     (.out 0x9be442b459c963611d48c05b37)
    ) (.pair (.pair (.out 0x1dd6b0c4852fa0446114a8156da8)
     (.out 0xc98a005941de891670c611162d3daa0ce21a80d8ef819eb46b5a9338b3b51)
    ) (.pair (.pair (.out 0x26936a11159b983d4b95e9453ea8cd8c774712a985d7cf6a93bf2e2f235ed40)
     (.out 0x5b617d59d7e1e3ace1e47e5eee31f)
    ) (.pair (.pair (.out 0x117da8fe32523cd21788d0cb284dfc0)
     (.out 0x762374d4522c823bb77b1a640fe4f57e2d49a92729e4eb3ac95fbbf087388989)
    ) (.pair (.pair (.out 0x169cc95ca3ba84ed6e1e900d270ad2fd26ab19607f04d1065f4d9eae8aa9165248)
     (.out 0x3590d58a7a1bda5e8834487194f7c087)
    ) (.pair (.pair (.out 0xa40b8df815f54ccd5f2eadcd501237058)
     (.out 0x454028abb56b3717213d992847912627466bfdb784fec0239152b715f0f6b1ad641)
    ) (.pair (.pair (.out 0x1f66362c7c33f3b3a24a5533e6942c6bb6f)
     (.out 0xd4147c8ddb9858b6d5cca50b5b2c84d847aab902074c2c6cf2f08130ef967befbcd0)
    ) (.pair (.pair (.near 0x12d3114cd86b8b8fa3d8e31402f1c2efaad3b40005c115ce55eace3b651484e8bf6379a0f449ae2e5b0963fc4d7b2701aaac2550ae4cbd6b635224862fd398ed120443f9)
     (.near 0x26277641cc119a14ab11b8412f85fd19dcc38b3f0dc90549fe05f1ed1ba37b5dcae89c7258c844dc84cf29cf4c9bf14666048135bf3bf7ea78c0bb6880821fea8a23d0b34ed46733a7ad81a25ada5597d250aca63dae632c)
    ) (.pair (.out 0x2897ebd7270828fafeec2b972c73856d65b7ad6963659480daa93f0dce0b4236755979)
     (.out 0x602905e83c5f1a56455bb187c5a1aff69770)
    )))))))))) (.near 0x20be3dcb4713a5047231feba154e5c8569d86d1149da0338189442004f1a2dcd2262ff2835feb6169d829458b98d80b4989a874b91fbc958d711082fc319ae7b7af35acf6f77bf1f85f27143ad9)
    ) (.pair (.out 0x56d6c4e9967f53664684f8)
     (.out 0x24a89446a042af9169cb4c5d62a0e19e0c3ff25f77306be062873a61)
    )) (.pair (.out 0x1100b89b2716d7a09379640b842447c0633255e7023c24dd56b0e6838f38777d2efbdf46e5fe526c18bad885b2aaf79e89dec9c3611e30c6bc02a22158)
     (.out 0x1c5b06d41b8a08566abe7)
    )) (.near 0x334d989a8e9e4a9e314930d2d431e4c94e5630a1bb9f3afcf93e5ae5497f72ecc63bb6b41955cdf7774e28d34e2ac0c6f0c264e55b719c3fefd53ac8e7baf0ae92a01cd394c5c7b3e2ab99dd24d1d8d569fa6ee26c5dbe09dc0f75afe176f)
    ) (.pair (.pair (.pair (.pair (.pair (.near 0x11a0d21aab095cfccd047f14be83ceabe08c5568acd75681b3446ab746d5cceffc8949ebca6a488cb59fc5ecf764f28716536699748a653686be21b08520ac228b0908bf3af2b8f52810c4cc11436c95d010ada8804fa9cd4de4a44eefdd3fc329f)
     (.pair (.out 0x582c60270cd15bf9d156a532ac999a5af8537556b050cace81af8756c346d0)
     (.out 0x1e1e6e10c66451536b3866f2029de4505becec9f98ead08eaa165c75fc1c43823a57c8883df07eec2965ad)
    )) (.out 0x4b86021cfcd896846cc32c112d8e9052fa8b81fd2)
    ) (.pair (.near 0x5c192f908d409771e5f824fea9dfa5778579e8038701c3f3fc2bf94a96a6243e9f895867656f31e45c13b677fcd5eddbe25ae90260dd7e80233a282c83476e6b53c6b529938d31052ea463da473078886d10fdb8fd8c40926a7a6e55b482463f6)
     (.out 0x6623ee24cc3bf938a0467560b260072cd9a8c683884a20b49c13c3ce572bb7a8b28ba8dce0e2d19a3a28fa9aefd6f2c3384ec)
    )) (.pair (.out 0x18a92542eeaefd7a2d4eb128c4809868bf6f6eab)
     (.pair (.pair (.pair (.out 0x4f7938b098662704747a2c62e6c3279696bc85c824b641d4)
     (.out 0x582c60270cd15bf9d156a534f17e3e40944b36a66bc28d77bf2da26e50bfa4)
    ) (.pair (.pair (.out 0x90dc97a268301123e8cc88266589414c7ff8b80849694d89604cce05d17e5165866f69b2c67c235c6274530a305c)
     (.pair (.out 0x33af831ce3f378fa2045da3759edcd2e35d50663c3af3dd8a807f699bb5e4ff2c)
     (.out 0x2e95fecb04565e1ccf3bf775d579db226ba3b7184d5f548dd1c)
    )) (.pair (.out 0xf3633d9cd2bd5b73861f92292e60a8c829865aa6f7f9c9075)
     (.out 0x10e07e677974129ad111959f228b16ba1933dafa3a2fdbc9e063e4e77828783d)
    ))) (.out 0x56d6c4e9fc273358e764e4)
    ))) (.pair (.pair (.pair (.pair (.pair (.out 0x14619f78d68d225dadbc22470761a39562d1335dca005ee91b28)
     (.out 0x1cc90978e5fe82d720fec660058bcad84191102fdeab02962743eed5cf9b1)
    ) (.out 0x89a20c8b13a6ab6faa922599281cb91040a8cb76b0741d0ed932081b73c38ed57552b23fd3f396408afcf)
    ) (.pair (.pair (.out 0x1a5804669ec2e6d05fa5f93250ad7f6c1c604ef1b7c63995e4a6833a75947bbea61e5721738cb6b1da86fe6)
     (.near 0x1c7a00311baa9e4e232be63a750b080493ea527591b35464894f40c40a18d8921aad2235173c620fa39683bdaa5aaf39cb59389744f327d000e8a0d2b8da9d4de15e4e394a71a26887d46008570b2594aae68e725d5008)
    ) (.out 0x25fdf62666feb36d263b50d)
    )) (.out 0x3361a738370d463b871ae5eb578e02c692d03f934519f7c6ebcb9f2cfd1c3e482aa3ab6b19fcec6cdde)
    ) (.near 0x9d1da35954c4c48476f02585a9d8cca87fe7f4ef4e97a4a6bb4ef65e31164ff51f16df878d96c6c5dd5f5d071f62ee61415354fe680bee83ce7d040745ac8116a10b327baf570b9aea6b9fdc6a61066ceb4705ecaa3f63ac0067eef17114ce)
    ))) (.pair (.near 0x10c0856befe0185d735bd13f9e1abda4ff74f5c1df3937d5374361993c921b13d83d4b54ee26777fd35d709896e96384e0e6a8c847a7b5a1f045a0419a08cbfa4f38deb83cb98815f27104db8f891e0ac7d97a46a7e0a325a06b4029bf26)
     (.pair (.pair (.out 0x4caf1a1835a8fb074cea9bbdbc19e1c763d9867bdc4a4c0db19bef5dcb058ab3d4daa2ddcf2273355)
     (.out 0x53c60024be067f8385d101e757b3cdd0b310a27081b82d40964837b)
    ) (.pair (.pair (.out 0x1100b89b2716d7a09379640b842447c0633255e7023c24dd56b0e6838f38777d2efbdf46e5fe526c18bad88fdbf7b5aca7e1e227827d1ad2f50533a1f2)
     (.out 0x1008e607085f3e682c9d015d47c96a64f2462f1788d445987b6ed6362)
    ) (.pair (.pair (.pair (.out 0x9f77c367299d3c5907258350025844f3625b17ab9bf615bfea1121f7e24098ad15a84917f3164307d3f0691d83ef888a3a3ee5f46a54faa57142b8e2082a)
     (.out 0x96637567f585484f0a6c89cbde480edcc4443fabba4ee8493994af5f30a)
    ) (.pair (.pair (.near 0x4396307eab6cc5384f6b8e5f5216901c049a2da48a768c7219ea70e31f815b254811df131ba7dd4f07f7dabfc0e9b76a0bdd805badbba4af83614e9d9dffcd4afbb18fb61501)
     (.pair (.out 0x5d7a23faa8d4bb2fefc06d49165fddeaead78590081bf01fcf24aaf95e0ffd7ef581f55899ee3caac6ac1c9dddfc9aea382909ac4f15b2657476aabd5f414e2)
     (.out 0x5827ad02405b70b2d50c3f8610fc1d3648cc419299e5e1208f815cef2c9032)
    )) (.near 0x10ffee43ed15155a31d5fcf893100a994f076b764c5bde7b3083ea8ced0952bcbc3ea0fac5cb6780d914f5cf72be13e307dc6a58f92e446c17cce69787)
    )) (.pair (.out 0x311b407589a3af1f08a0d42dabd8d5d525f6f038130a174b94548380d3)
     (.out 0x3412355b27b5f45bc3a3c26344af1bbd2fca271376d830e5d97dc1f2e69cedef5fe35bc9205adc6b0bbc3738a59dd5ff172efe082e699837faf98713231)
    )))))) (.pair (.near 0x578555cb6d102bb3fca63ac48861e93eaecb8bcb1610d01b4011aa4f9a7df0bb452b55533a4121f4a3ddb9f8a17f6b339c37b07ed9a07104e74c69d41f86c66a1b3132cf795fbb8b66957d3c659ecf109462e005db17d697dc30479997)
     (.pair (.out 0x141c894e8449)
     (.out 0x4cf5308e475261de6fc6f86030f91c767ed00254b0f73a80f1aa2b68fbcdb976996f30fd6c8465b5eca8152e6ffa)
    ))))) (.pair (.near 0x30c0d2081101f91378426f111479343360516c9391d64978d32d34d21724b77552f1b227c6f5177fe7b1a2800ccf915d4b80cb51d031ed731f48e46a62de691957542c7b97628959624e2e3171599613884aa6c569bbc7be746056)
     (.pair (.pair (.near 0x34c2a19e1edacff11d308deca35710431e48800071f0cd0bb8989c88d046ca09353d4f563f2942c36f918aea26598a5c0c406630de552db55c6c64968cb70f335bda4fbf9d86b23af637d67caee1f68a8c6)
     (.near 0xfdcdf24a3a65d87481fc89bc2072b1e75332e76420d30ad5224c081da5d3c695be34a92a11815517fcf703e3c1517027da154dce09a623e93a9809bbe06a0efeec26ce940e7696d31559a38aa587e10032794e69d)
    ) (.pair (.pair (.out 0x38e2f9e73c239694856e6ba9c18fda799e4ed4a1dfa5b7d6c04dfc4bfbb4c3799dd152bc8b557665008166f1bf7b429ce)
     (.out 0x2e647d0f628a67006dd28bd5051d1542e41655a22d9ad99fbf02d9a9349c5f9efd3ca)
    ) (.pair (.out 0xa7291cbe70fd3281bb7373a931913fe5ed6943cc9a522420ba6c2bb0a4adce307e6f4883490911874159)
     (.pair (.near 0x14f8e3a47c052d07a96ac9cc3b47bb243ba348ae96bd263a416434b5ffd8aa7ff6f6de605ed19df5eca069172dc0e75652745020aadf16ea9125758222d26f217857)
     (.out 0x165022e59d98663368e40b68ca)
    )))))) (.pair (.near 0xfeb5eb4443f568e31b7a6e10175f1b2bc2f7c45157f70cea2ff1678d8896079e6d6c2028a1bc8fabe980b43ef4900720e3481157d739173f551455c352e805bb621d3c82306b76376d8727b0f6ab519fa509b015d23b12fb2567)
     (.near 0x2441fe0aa2e5c9f1118b709d437715a125b1ab265a2d11b076f774cc3c78eeeea56d3a6d0d34de7166ed311ca5b9acf204088954bd47749f2a4a7e1f3ca919a8ebea8d69747ddf9bbaf8f740aa0e48783898d8a04)
    )) (.out 0x1999cab)
    ) (.pair (.near 0x1b2866b4a5792aa3096f0a22c4c1f509402ee390d463454b9d7997acff8785216b1800deb1d15bfadf6d5ce4e9c6a3e45f74f8c9492aa8989ca2f45a57f40f7afbc76ef41362f0cc14650e7fc5a69ba3a240ba984a7e513f0f)
     (.near 0xc0ea63c8dea4a31e133eccd761c2a4694679f88767506a7791b9f3bf7659506e8d354ab4927ad8308d18d0a387953af498c1f6d6981e7eca)
    )))

theorem ok : check paths (5121796018783465234, 41505174165846491136) (3000545536664130305, 24315330918113857602) = true := by decide +kernel

#print axioms ok
end CollatzConjecture.B09FiveNineData

/-! The full depth-five signed output at h=9. -/
namespace CollatzConjecture.B09FiveNine
open B09BottomDescent AdjacentSmoothTransport
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 950000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv
private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t


omit inv in
private theorem index {A B C D j d : ℕ} (J : ℕ) (eq : A*d+D=B*j+C)
    (cop : Nat.Coprime A B) (res : B*J+C ≡ D [MOD A]) (lt : J<A) :
    ∃ n, j=J+A*n := by
  have h : B*j+C ≡ D [MOD A] := by
    rw [←eq,Nat.add_comm (A*d)]
    exact Nat.add_mul_mod_self_left D A d
  have e : B*j ≡ B*J [MOD A] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl C)
    (h.trans res.symm)
  have he : j ≡ J [MOD A] := Nat.ModEq.cancel_left_of_coprime cop e
  unfold Nat.ModEq at he
  rw [Nat.mod_eq_of_lt lt] at he
  exact ⟨j/A,by rw [←he]; exact (Nat.mod_add_div j A).symm⟩

omit inv in
private theorem digits {w t c : ℕ} (out : 8*w+5=c*t) (odd : w%2=1)
    (res : c%16=9) : ∃ d, t=16*d+5 := by
  have e := congrArg (fun x : ℕ => x%16) out
  change (8*w+5)%16=(c*t)%16 at e
  rw [Nat.mul_mod c,res] at e
  exact ⟨t/16,by clear * - odd e;omega⟩



private theorem oddCover {j q g t w : ℕ}
    (scale : 48341+59049*j=32*q) (run : 729*q+1=8*g)
    (entry : 9*g+25=256*(8^9*t)) (out : 8*w+5=81*(9^9*t))
    (odd : w%2=1) : B09Binary.Result P (b9 j) w := by
  rw [←Nat.mul_assoc] at out
  obtain ⟨d,hd⟩ := digits out odd (by decide)
  norm_num at entry out
  have eq : 140737488355328*d+43980465111040=387420489*j+317171989 := by
    linarith only [hd,scale,run,entry]
  obtain ⟨n,rfl⟩ := index 17367201127059 eq
    (((show Nat.Coprime 2 3 by decide).pow_left 47).pow_right 18 :
      Nat.Coprime 140737488355328 387420489) (by decide +kernel) (by decide)
  have ew : w=3000545536664130305+24315330918113857602*n := by
    linarith only [scale,run,entry,out]
  have s := B09Binary.sound inv B09FiveNineData.paths
    (5121796018783465234,41505174165846491136)
    (3000545536664130305,24315330918113857602)
    (by decide) B09FiveNineData.ok n
  unfold value at s
  dsimp only at s
  rw [ew,show b9 (17367201127059+140737488355328*n)=5121796018783465234+41505174165846491136*n
      by unfold b9;clear * - n;omega]
  exact s

theorem close {j q g t w : ℕ} (paid : Paid P (b9 j))
    (scale : 48341+59049*j=2^5*q) (run : 3^(5+1)*q+1=8*g)
    (entry : 9*g+25=256*(8^9*t)) (out : 8*w+5=81*(9^9*t)) :
    Q P (b9 j) := by
  have cost : 6*(8^9*t)≤b9 j := by
    unfold b9
    norm_num at scale run entry ⊢
    linarith only [scale,run,entry,Nat.zero_le j]
  have p := B09QuarterRay.upper inv paid out (by decide) cost
  rw [B09TritEscape.first_arm inv scale run,B09TritEscape.left inv entry out,
      B09Reentry.arm inv paid scale run entry (by decide) (by decide)]
  by_cases odd : w%2=1
  · rcases oddCover inv scale run entry out odd paid p with ok|prev
    · exact ok
    · exact B09QuarterRay.exitAt inv paid entry out (by decide) cost prev
  by_cases div : 4 ∣ w
  · exact B09QuarterRay.quarterAt inv paid entry out (by decide) cost div
  obtain ⟨m,hm⟩ : ∃ m, w=2+4*m := ⟨w/4,by clear * - div odd;omega⟩
  rw [show 2*w+1=5+2^3*1*m by clear * - hm;omega,
    nf inv 3 5 1 2 3 m (by decide +kernel)] at p
  rw [show w=2+2^2*1*m by clear * - hm;omega,
    nf inv 2 2 1 2 3 m (by decide +kernel)]
  exact p

#print axioms close
end CollatzConjecture.B09FiveNine
