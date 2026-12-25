import Collatz.Community.Ledger.AdjacentSmoothTransport

/-! Direct interval descent from only the three bottom classes at price 2048.
The affine word semantics and preservation lemmas through walk_label are taken
from Principia's TriplingTowerForkRoute. The compact base-7 encoding is that of
TriplingProfile214Core. The descent cover and bottom-only bound are new. -/
namespace CollatzConjecture.B09BottomDescent
set_option maxHeartbeats 10000000
set_option maxRecDepth 50000
set_option autoImplicit false
abbrev Form := ℕ × ℕ
def value (u : Form) (k : ℕ) := u.1+u.2*k

def stepForm (afford : Form → Bool) (x : Form) : ℕ → Option Form
  | 0 => some (2*x.1, 2*x.2)
  | 1 => if x.1%2=0 ∧ x.2%2=0 then some (x.1/2, x.2/2) else none
  | 2 => if x.1%2=1 ∧ x.2%2=0 then some ((3*x.1+1)/2, 3*x.2/2) else none
  | 3 => if x.1%3=2 ∧ x.2%3=0 then some ((2*x.1-1)/3, 2*x.2/3) else none
  | 4 => if x.1%9=1 ∧ x.2%9=0 ∧ afford x=true then some (9*x.1-1, 9*x.2) else none
  | 5 => let y : Form := ((x.1+1)/9,x.2/9)
         if x.1%81=8 ∧ x.2%81=0 ∧ afford y=true then some y else none
  | _+6 => none

def follow (afford : Form → Bool) (x : Form) : List ℕ → Option Form
  | [] => some x
  | op :: rest => (stepForm afford x op).bind (fun y => follow afford y rest)

theorem linear (k b t a s J L e f : ℕ) (h : J*b+e=L*a+f) (h' : J*t=L*s) :
    J*(b+t*k)+e=L*(a+s*k)+f := by
  nlinarith only [h,congrArg (fun v:ℕ => v*k) h']

theorem test_mod (a s k m r : ℕ) (ha : a%m=r) (hs : s%m=0) :
    (a+s*k)%m=r := by
  rw [Nat.add_mod, Nat.mul_mod, hs, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod, ha]

theorem double_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (n : ℕ) :
    P (2*n) ↔ P n := by
  have e : Even (2*n) := by rw [Nat.even_iff];omega
  simpa [shortcutStep,e] using hp (2*n)

theorem odd_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y : ℕ} (hm : x%2=1) (eqn : 2*y=3*x+1) : P x ↔ P y := by
  have odd : ¬Even x := by rw [Nat.even_iff]; omega
  have step : shortcutStep x=y := by rw [shortcutStep,ite_eq_right odd];omega
  simpa [step] using hp x

theorem move_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {afford : Form → Bool} {k : ℕ}
    (gate : ∀ c : Form, 0 < value c k → value c k%9=1 → afford c=true →
      (P (value c k) ↔ P (9*value c k-1)))
    (x : Form) (op : ℕ) (y : Form) (hm : stepForm afford x op=some y) :
    P (value x k) ↔ P (value y k) := by
  obtain ⟨a,s⟩ := x
  rcases op with _|_|_|_|_|_|op
  · simp [stepForm] at hm; subst y
    simpa [value,Nat.mul_add,Nat.mul_assoc] using (double_label hp (a+s*k)).symm
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have eqn := linear k (a/2) (s/2) a s 2 1 0 0 (by omega) (by omega)
      simp only [Nat.add_zero,Nat.one_mul] at eqn
      change P (a+s*k) ↔ P (a/2+s/2*k)
      nth_rw 1 [←eqn];exact double_label hp _
    · contradiction
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      apply odd_label hp (test_mod _ _ _ 2 1 h.1 h.2)
      exact linear k ((3*a+1)/2) (3*s/2) a s 2 3 0 1 (by omega) (by omega)
    · contradiction
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have eqn := linear k ((2*a-1)/3) (2*s/3) a s 3 2 1 0 (by omega) (by omega)
      simp only [Nat.add_zero] at eqn
      exact (odd_label hp (by omega) eqn.symm).symm
    · contradiction
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have e := linear k (9*a-1) (9*s) a s 1 9 1 0 (by omega) (by omega)
      have mod := test_mod _ _ k _ _ h.1 h.2.1
      have pos : 0 < a+s*k := by omega
      have g := gate (a,s) pos mod h.2.2
      dsimp [value] at g ⊢
      apply g.trans; rw [show 9*(a+s*k)-1=(9*a-1)+9*s*k by omega]
    · contradiction
  · simp only [stepForm] at hm
    split at hm
    · rename_i h; simp only [Option.some.injEq] at hm; subst y
      have e := linear k ((a+1)/9) (s/9) a s 9 1 0 1 (by omega) (by omega)
      have mod := test_mod ((a+1)/9) (s/9) k 9 1 (by omega) (by omega)
      have pos : 0 < (a+1)/9+s/9*k := by omega
      have g := gate ((a+1)/9,s/9) pos mod h.2.2
      dsimp [value] at g ⊢
      apply Iff.trans _ g.symm
      rw [show 9*((a+1)/9+s/9*k)-1=a+s*k by omega]
    · contradiction
  · simp [stepForm] at hm

theorem walk_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {afford : Form → Bool} {k : ℕ}
    (gate : ∀ c : Form, 0 < value c k → value c k%9=1 → afford c=true →
      (P (value c k) ↔ P (9*value c k-1)))
    (word : List ℕ) (x y : Form) (hw : follow afford x word=some y) :
    P (value x k) ↔ P (value y k) := by
  induction word generalizing x with
  | nil => simpa [follow] using congrArg (fun t => P (value t k)) (Option.some.inj hw) |> Iff.of_eq
  | cons op rest ih =>
    simp only [follow] at hw
    cases e : stepForm afford x op with
    | none => simp [e] at hw
    | some z =>
      rw [e] at hw
      exact (move_label hp gate x op z e).trans (ih z hw)

def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, n => if n = 0 then [] else (n % 7 - 1) :: unpack f (n / 7)

abbrev Bottom (c : ℕ) : Prop :=
  c % 144 = 91 ∨ c % 288 = 244 ∨ c % 288 = 82

def Paid (P : ℕ → Prop) (B : ℕ) : Prop :=
  ∀ c, 0 < c → Bottom c → c < B → (P c ↔ P (9*c-1))

def gate (a d : ℕ) (c : Form) : Bool :=
  decide ((c.1 % 144 = 91 ∧ c.2 % 144 = 0 ∨
      (c.1 % 288 = 244 ∨ c.1 % 288 = 82) ∧ c.2 % 288 = 0) ∧
    c.1 ≤ 2048*a ∧ c.2 ≤ 2048*d)

theorem gate_ok {P : ℕ → Prop} {B a d t : ℕ}
    (paid : Paid P B) (fee : 2048*(a+d*t)<B) (c : Form)
    (pos : 0 < value c t) (_ : value c t%9=1) (ok : gate a d c=true) :
    P (value c t) ↔ P (9*value c t - 1) := by
  simp only [gate,decide_eq_true_eq] at ok
  apply paid _ pos
  · unfold Bottom value
    rcases ok.1 with ⟨h,g⟩ | ⟨h|h,g⟩
    · exact Or.inl (test_mod _ _ _ _ _ h g)
    · exact Or.inr (Or.inl (test_mod _ _ _ _ _ h g))
    · exact Or.inr (Or.inr (test_mod _ _ _ _ _ h g))
  · have u := Nat.mul_le_mul_right t ok.2.2
    rw [Nat.mul_assoc] at u
    have v := ok.2.1
    unfold value
    omega


def Drop (P : ℕ → Prop) (x : ℕ) : Prop :=
  ∃ y, 0<y ∧ y<x ∧ (P x ↔ P y)

def Solved (P : ℕ → Prop) (B n : ℕ) :=
  2048*n<B → Drop P n

inductive Cover where
  | leaf (l : ℕ)
  | two (x y : Cover)
  | three (x y z : Cover)

def check : Cover → ℕ → ℕ → Bool
  | .leaf l,a,d =>
    match follow (gate a d) (a,d) (unpack 1024 l) with
    | some y => decide (0<y.1 ∧ y.1<a ∧ y.2≤d)
    | none => false
  | .two x y,a,d => check x a (2*d) && check y (a+d) (2*d)
  | .three x y z,a,d => check x a (3*d) && check y (a+d) (3*d) && check z (a+2*d) (3*d)

theorem sound {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {B : ℕ} (paid : Paid P B) :
    ∀ (c : Cover) (a d : ℕ), 0<a → check c a d=true → ∀ t, Solved P B (a+d*t)
  | .leaf l,a,d,_,ok,t => by
    intro fee
    simp only [check] at ok
    split at ok
    · rename_i y hy
      obtain ⟨p,q,r⟩ := of_decide_eq_true ok
      have n := Nat.mul_le_mul_right t r
      refine ⟨value y t, ?_, ?_, walk_label hp (gate_ok paid fee) _ _ _ hy⟩ <;>
        unfold value <;> omega
    · contradiction
  | .two x y,a,d,ha,ok,t => by
    simp only [check,Bool.and_eq_true] at ok
    rcases Nat.mod_two_eq_zero_or_one t with h|h
    · have eq : t=2*(t/2) := by omega
      rw [eq,←Nat.mul_assoc,mul_comm d]
      exact sound hp paid x _ _ ha ok.1 _
    · have eq : t=1+2*(t/2) := by omega
      rw [eq, Nat.mul_add, mul_one, ←Nat.add_assoc, ←Nat.mul_assoc,mul_comm d 2]
      exact sound hp paid y _ _ (by omega) ok.2 _
  | .three x y z,a,d,ha,ok,t => by
    simp only [check,Bool.and_eq_true] at ok
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with h|h|h
    · have eq : t=3*(t/3) := by omega
      rw [eq,←Nat.mul_assoc,mul_comm d]
      exact sound hp paid x _ _ ha ok.1.1 _
    · have eq : t=1+3*(t/3) := by omega
      rw [eq, Nat.mul_add, mul_one, ←Nat.add_assoc, ←Nat.mul_assoc,mul_comm d 3]
      exact sound hp paid y _ _ (by omega) ok.1.2 _
    · have eq : t=2+3*(t/3) := by omega
      rw [eq, Nat.mul_add, mul_comm d 2, ←Nat.add_assoc, ←Nat.mul_assoc,mul_comm d 3]
      exact sound hp paid z _ _ (by omega) ok.2 _


theorem join2 {x y : Cover} {a d : ℕ} (l : check x a (2*d)=true)
    (r : check y (a+d) (2*d)=true) : check (.two x y) a d=true := by
  simp only [check,Bool.and_eq_true];exact ⟨l,r⟩
theorem join3 {x y z : Cover} {a d : ℕ} (l : check x a (3*d)=true)
    (m : check y (a+d) (3*d)=true) (r : check z (a+2*d) (3*d)=true) :
    check (.three x y z) a d=true := by
  simp only [check,Bool.and_eq_true];exact ⟨⟨l,m⟩,r⟩

def c1 : Cover :=
(.leaf 0x328)

theorem ok1 : check c1 3 16=true := by decide +kernel

def c2 : Cover :=
(.leaf 0x1741)

theorem ok2 : check c2 11 32=true := by decide +kernel

def c3 : Cover :=
(.two (.three (.two (.three (.three (.leaf 0x1e848746da44530656207e9894aa9875f0002d16062b5f42efbeace69f5abde7a0cebb044936274308c5bf672778f9523df26c10cb30f2fccbd6931dbe93d1)
 (.leaf 0x67e80cf67a5d7b41178fcaf6720eb5c6870c1fcb9d51f6ea2df6edc9ddbc206ca18cf39c00166c08496043d1750473e6f2d1a87bd61a00da8dfa55f4653)
 (.leaf 0xc85175bcf3723d2e17fa710f55e80f02159b1de3c1301ff05c56a4f18237932d5267135fd648cc7)
) (.three (.leaf 0x5348704dde95feee61954a085278fc6b55fa8ac228ab1a22d044fc68880ac7c0063bd620f)
 (.leaf 0x2158946e97eab3ba31d16a17ee88fcd3a00ab8a0f7fa92c80c71fa954f1423c783c0d56f75c6a751cf0dacdcc013c05a7ce8)
 (.two (.leaf 0x2df84042cfe)
 (.leaf 0xd5fcc70993ab470164)
)) (.three (.leaf 0x1ad6d1f1cf061f5e55e80743ee47074a)
 (.leaf 0x217ad4c4a3fb2e152b0d4160b5f5ed93479f1a5051f7b0ae7062e088c85421ef5c33f2ba826e1dcbd9)
 (.leaf 0x12a65aa80a7c8243b36d1ba6ca2c4b021dcbb2ff67e87bd152737bd737ceb1d3c96885022c0d5f)
)) (.three (.three (.leaf 0x218bb1cfd1133ded479dfe0ea04e7cb5d7f3341f68241c6662ed6411bd76aadf60ea884d7568732119)
 (.leaf 0x12afbf73a94ed53545f6b8c8c3899c97c9544ff60693750e8c60e9be83bae9ae1311fe64341eff)
 (.leaf 0x1ad6d1f1cf061f5e55e80743f5d63be0)
) (.three (.leaf 0x49d7b516aee14120f74ffe38121f9cedd8908d786f49b679d596f0e08b0059af845649fc21de66b1c555042575760240abbb31dd74d67ebdd7)
 (.leaf 0x1e848746da44530656207e9894d782a9be38b649039aaf5f2191837d96992cc48fa144318d1f58c2b4bfdcbe8b36f0486f8356274170ca05734b678b8a1d5f)
 (.leaf 0x681c63519c2e8ecabf931fc729a20b57cae76f69332128f2fe92d97a28b4004e95e6b4e618e97ae16ecec3dc40058a2a5d857f8084c285da57c27a5f575)
) (.three (.leaf 0x539ecafdd6afe825cd0915d4140d5b9eac00062f20e9d189fcf959fc6eef08bcc50bb6f2d1d4b63b9077857d6af765b49de16197be3816f198fea1)
 (.leaf 0x5348704dde95feee619549e8e33ea97521ff41d0f1a8153b9d443d8602a4160783f0eb035)
 (.leaf 0x2158946e97eab3ba31d16a17e5243134cdb7c70e6e5cc3fd16b7eb77d7acc53c9dd37e553b729be54cccba4f5a70587360f4)
))) (.three (.leaf 0x938742693560ea54bc691337673301f18df74)
 (.leaf 0xa652b737789701c319336e9e432456c30fa8ccf36fe382ec4ede147b7b2761665fdc038b7)
 (.leaf 0x6f962c7088085615d7d94aaebe069407a469cf541e1bea1ee904e450345313ce0ee30814623)
) (.three (.leaf 0x6a0a5b48d324563c6129763b56b3cb823ef8b62ab593181ccb935f09f03190be1efe)
 (.two (.three (.leaf 0x6ec01f56cb7079e51)
 (.leaf 0x68a2cc2b05494a81c41297081757)
 (.leaf 0x5e052fb6d02e8014b82fcc1139ffc8045db0c6638b4f2552dfc845de5fa4e92f8c78887ee51db9b3416601d610c832e2bca351310a81f)
) (.three (.leaf 0x5dd5ec21178c4ad78bd6bdf9dd3674c4f87f5786dedc159dc7653583e0b6395a73603272b0bc1b45bec6ffdaa3731d4e4aa90855e7ee9)
 (.leaf 0x6ec01f56caf7869bb)
 (.leaf 0x68a2cc2b05494a81c4128f78e2c1)
)) (.leaf 0x853a6cf8fd9bcce6528b198)
)) (.three (.two (.three (.leaf 0xa6e54d6)
 (.leaf 0xa6e54d6)
 (.leaf 0xa6e54d6)
) (.three (.three (.leaf 0x8ffbecd1e7bc1ebc8d6c36c785540d4daa868cfccdc281eacf170b81328e8de5dae99fe29711be29fefdf172a5d906227d85da6723427a)
 (.two (.leaf 0x1b14c678e8c1ced115f4949c12db06f1e340f93015d56ffb72a476)
 (.three (.leaf 0xbd7bbdd607988905fb001fc094cbd2de)
 (.leaf 0xe656139f3b9dad9b311ed7273b24ec018ea31715aa7b5402e7a7028df444)
 (.leaf 0x11a6e7d09c93f0ff69afd08fa4374ab2f50ed40e72b21d4416f83e6cd633e8740b0941101c4cfd673de8c39b9)
)) (.two (.three (.leaf 0x8c5fe1fb11de1b16c43108600a9a03)
 (.leaf 0x424caf3fbedc1f6760ad420be1eae268a85f26915283e080a5acdda1c5f4cfd7b25acbee414a9595d09a872ebf7e0bd1dfa10faeb17a3af4e4bf3d)
 (.leaf 0x10ebdd85666cbbc29aa48384f03279b2b7d1eaedca0f90dc7746aea4653a5681eb77f70c78f0167ec9)
) (.leaf 0x1b14c678e8c1ced115f4949c12db06f1e340f93015d56ffb72a476)
)) (.leaf 0xe392539f00cc4093aee0)
 (.leaf 0xe69fc0675a9044f5584b5b321082d2e9cefa25050801c1a36252888a82e1)
)) (.two (.three (.three (.leaf 0x45df99cedebc0a625)
 (.leaf 0x5348704dde95feee61954916a4e077ef2d649c73000ee723fbacf7aeea271aef9e7eb65db)
 (.leaf 0x15ef72819c92168fe77210c3e493d2722ce206918da3807fb6cc7eb45b6b2d80eb761f0fd27e77dc55c6c69660f7f2c5ac0bc59edc90383b84e98d65e61fe81411130296717274e5fb93c5ce9cbea)
) (.three (.leaf 0x246fedde20a5cb69ad06a544f423208d083e3e885032998633367a012547f131bd63217c53)
 (.two (.leaf 0x817c0fe2e83c15a981d0761eba9bafd7d7c7d99ff74eb2ba9a43d52404f3af491f2d0488634023)
 (.three (.leaf 0x3361fcc9f50259777369e9feb8d79a1d80ade627282b923da099f482535c4cdcccf63af1bb1c80a19d2)
 (.leaf 0x698d2e94786fc5363d1ffd216d9d)
 (.leaf 0x3a2391f4143589500be97ebc8e168a64d7b60cf2b66c265695b0da350614bf33b7df1ed27d2b6900b346908a06e936f1ef388eb7ad9b3a16910b8f4666a289bcf8)
)) (.leaf 0x1ad5cb2ccc17a7b2041f68cb6b96d6f2)
) (.three (.two (.leaf 0x709cbb99cef4652f1e1510907cb10023f726222eafa248a430444efc54c0ad1fbe4719bfba16b58234a8923bad0eab5ec)
 (.leaf 0xb2f466acddf353512d38f111a2fb32aae07488d093c4814750d8636bb6e124331750e2a3a9ca593c7afc13a328b87db59ef3505f1e83375fab9690147ad6a895e675717d4f97c163545febf16223b388af87ae7069f5422fac)
) (.leaf 0x17ae58cb2109a8b0b0f8792df36757e5b98bd26c6c170262b32e59a2cd4f2e766a6d1fced966490d3ea45955b8c)
 (.leaf 0x74fcfdc312fb47895e241e3260d422b6f8a708209cc449c77b9749751c290d0b1293e7449959d1886d05e720eebe1bd2a8300fc8a227fe4)
)) (.three (.leaf 0xa6e54d6)
 (.leaf 0xa6e54d6)
 (.leaf 0xa6e54d6)
)) (.three (.two (.leaf 0xa6e54d6)
 (.leaf 0x38e356c02f3431850ba059e85c8414db51c1b9d3df6e0f99f0114c4eb619c1e82181367fb662680eb018ebf2a6ce5ca40)
) (.leaf 0x938742693560ea54bc5acb78ab364ad3faca4)
 (.leaf 0x79ee492616ab3deeeb07c0fe4c88264e253f63de18f018f92)
)))
theorem ok3 : check c3 27 384=true := by decide +kernel

def c4 : Cover :=
(.two (.three (.leaf 0x1d9ea7)
 (.leaf 0x1d9ea7)
 (.leaf 0x1d9ea7)
) (.three (.two (.three (.three (.leaf 0x1045e21488b012189958a3a555b84dc)
 (.two (.leaf 0x16ac05071d597c285184638c4726bf4da055fa25a0bc71db1865c10c7ddc05e093a60b9da12f68e3c43a)
 (.leaf 0x6110d91232a831271ab0308ce1d62e26e993c32a166efc51d325e642db85b48b234c82133a5e420b0811261cbd5a25)
) (.leaf 0x1d3665d12adafafcb972d045b87044704a6)
) (.three (.two (.leaf 0x2664121a0f94d50bcfb377f188f77bb1d35749ccecce456d8bec7342efddfb80ac2f132a5c1aad052)
 (.leaf 0x2aede3942133a62dcb61e482742224540d154783433cc3a0c1415001fdf805e695fba935f594fa81cb74ab014d75fc3276a405e8ba10c0072fc10df74e1b03b5aa05967c86bc8e014d9452dc8e359f839c8b0b72ce7c4d7c5ec7c28428525f4e9b4a5277a9ff7c02870cc66ece97509e311a3fdc8403dc82487bf5d9)
) (.leaf 0xe22a6ebe5e20e6405fe93ecbb33666659bf725621e3fb88c96918d32deb8b7e146fac41af1ddf80640255a8c6c459daed0be365bdc052c75ffc)
 (.leaf 0x7b1b74a08d0dadfb42edf0e6a83528634e0ed5960095f117fbe13a37676e0f93760e6ab67520f91c25bd71a3914278e9872c00d41dbeb3f352526f)
) (.three (.leaf 0x5348704dde95feee61954fc6a0bae69fac06ba6ff8808308fae36885a945443514aa08351)
 (.leaf 0x6ce87c86c4d9347006b5236362a772fd656ea2a5fc1d48507999b8bbe8dba4c888a1a360a439097202300526473e5f7cd39f35cd1b4d5cde2423133e241b6c42c52829b2b080b2dcdb11)
 (.leaf 0x45df99cec916fd39b)
)) (.three (.three (.two (.leaf 0x5c0324b299f4d3e32aba6c2f18b503fc5ba8935f1821ab3261f5bd3106eca76093e3ab0941825059064eb24eac4f1026cea7446c4103aab12c62c71d9d5951354aa6dccb458c46e3124dde13816a3d66d7f4fb6c5c58207338a9103a138705d57476947c)
 (.leaf 0x5a99bae)
) (.leaf 0x45df99cec89e09f05)
 (.leaf 0x5348704dde95feee61954fa7318093a9780b717ec17d7e21c7e2cfe764fa51af14607703f)
) (.three (.leaf 0x1ad5cb2ccc17a7b2041f68ca09b6cfd2)
 (.leaf 0x9783a54fc91340628f0d18ed0b5c512a32e6d4a4ed2d2630f3d9006ba09cfdd9aa655c23049d21af886600e197592e2b2d7f0de482deed0948d84)
 (.two (.leaf 0x5a99bae)
 (.leaf 0x8e412b8bbc63731fc40982b9b5f1e37ea43ab59850b3923fc51be15f32efb08b70e8c5)
)) (.three (.leaf 0x4779513f637bd052a32dae04b799a27ade64d8828d0b66b64e0d)
 (.two (.leaf 0x5a99bae)
 (.three (.leaf 0xa0d551f0ef996976dc6c17a9455154993d9787d8d7a10f29e0af2d84c44e180bdf4dd932da5d0a9e48bb30113fcdff4d65175141ddf0600fac1a2f453b56)
 (.leaf 0x1b90a23672894cea6b3a6718aa442bbc45875d860297f0639f133038f56cbadb9560a8d5c64f8bbd3872e625204b4daf59ae08563c0d0c79)
 (.leaf 0xbbd8689259fcde0c787031cd4d228aae)
)) (.leaf 0x31c68687a1944247a9b11a40905775234c2537c801d3b3bad26390421fc6b9037fd07f0d273b4e41c33341bb4d5f52dcde)
))) (.three (.leaf 0x79ee492616ab3deeeb078ee3182ac608845cf8a9b10b097f2)
 (.two (.three (.leaf 0x486e4bd30d7b9ff221e76dc84095e2bc9a3f6d1b6a358b4491f569a7c5eea10d3d8d72e44488dbc73c79a3a6a8b1)
 (.two (.leaf 0x94e29d553fca8dfd94e9ce1e7dade0c2b4db8ef7e3639c0e3302b15e6e3)
 (.three (.leaf 0x39a6c311ad25309759a3134ac434eef61c506c4817d3f364bcee2bbe0a37c2295869e7dd4b3d6865818eafcc4635b2844dcda07c8a69bf23aa623ea566af006fcc7d484d7)
 (.leaf 0x34128172352c23a9699d6b2878d40df9e438b1d5170bcf3cfddcfdf760bb10e49dd64eff154847cce576c92f447cada02c63845d844758e3b77b8bfd954)
 (.two (.leaf 0x1ff1c7aad)
 (.leaf 0x1284cc4daba14e8e0a6d884284ea2e03efa32455e480baac3942a624edeb80886b45170e607ee7f96cb106050e68293b6f456039329d0d996d5a0b00bc07e)
))) (.leaf 0x4fd6093d987fdd8f119b2dbe2b7c861be46cdd60fd8b2542c4ce66f20c1ec304a6)
) (.three (.leaf 0x4fd6093d987fdd8f119c45e917567c8326d5f9c4e29e80ef7d09fef6e0bee9f820)
 (.leaf 0x486e4bd30d7b9ff221e76dc84086a82a8ae0d55caff96586a1eff4a90995e0d511018292ebfcf9eb9c8ba6881405)
 (.leaf 0x24ed195dee6d8e739a05b118f3d2fbef573d9e42b846c9fd8aa1a0cc34f9636953fbf279d00bbee202609a0c3af2a4ebd8a3f4aaebe442aca2)
)) (.leaf 0x938742693560ea54bc0990743b6392f9e0d44)
) (.three (.leaf 0x4a4f208782defbecb47)
 (.two (.three (.leaf 0x961d1ed33607c25ac2482d1dbbca80fe89d5b3019447c95a49bf2543047e3b5055f3d8738faa173734b71ee56892d0daadba7f188243686a6a7f782737)
 (.leaf 0x8ffbecd1e7bc1ebc8d6c36c6764d3232a44dd9558407533ac415b1e9a2ef679b8cdfe9f03798f30f1976e02f9663baaee2357df12097aa)
 (.leaf 0xa406a44da495b2b46dd3bf3380114fc6f996ed525044141a881ef2a1b83bb9be5542f3d9b1910405b56eaeaf67241447)
) (.three (.two (.leaf 0x20c467ea62284136ecc5e0de37b753eb61ce9ab3b9)
 (.leaf 0x1a9618a5633a1afaafefa85c9b5adfa3a61f7)
) (.two (.leaf 0x1a9618a5633a1afaafefa85c9b5adfa3a61f7)
 (.leaf 0x18d5764b4500d72e40c5d4a266c4e4580e6503e590cfee37b2f4938015540cbea8b30267880ba64fa4aec6407f2692c8da7ea24dcd0d1493905fbad06c9c6b06e24af0bf8c6439e63ef579f063d917a185dafdae7ed78183983200a2eafc40e7281452a303612a10246)
) (.leaf 0x7fd425169f441411821c49c40d264d471c160304ebff028b7dddda23a0676f6854a8f8c243cd96532d6ba)
)) (.two (.leaf 0x1502f6c10fab9a732f689e4e02bf21e6f516282493a162479912e2ba8a544ef208)
 (.three (.leaf 0x130952a52dfcd4d2e3b5491)
 (.leaf 0x3824b3f8a8a0c48ce464764f58782609ea064b2d5449653f4fe433536)
 (.two (.leaf 0x5a99bae)
 (.leaf 0x546a701de96023a33b1e57a5a81bcc6e4f501d40bc5aae090f7ee960be4b592dbda192e7be2185231949a7184b4e3f41b265a42814fe6cd68)
))))))
theorem ok4 : check c4 219 384=true := by decide +kernel

def c5 : Cover :=
(.two (.three (.two (.three (.two (.three (.leaf 0x6e917a9f1749f89bd)
 (.leaf 0xe5a14bcd3dfa6eaa4d2e1b028dc77f17d3e6db2b5adeefcf639e2465631c57b4c1eff744d5c93db7e7d29e9d1)
 (.leaf 0x5c567988c062de6a9df11eb7395f38131e3d8d303cd9c485e66d57d82351c5c740802a8117235665f9f1008)
) (.three (.leaf 0x5c567988c062de6a9df11eb68383b1c293cda8537f0f3c72cb0b2efd641b704d6db8611dcff795a3e989bb6)
 (.leaf 0x6e917a9f16d105527)
 (.leaf 0x14c052094f4218a6d3171979384a841b377adc3375ef9605e83518b81eb74a8e4a5c7fb222ce7fd1860e79bd3da90e4ff6af6ff4144f9e)
)) (.leaf 0x24c24d86d224d6f30f8656cc7c12c34817c4106fa673c4006807fc92230fd8959ec40f7cd7)
 (.two (.three (.leaf 0x145288e2428a344105a578cc661f7e16f6d5736d5325522e04559b3de6b452a5f4c7cd)
 (.leaf 0x254094052810c54788e0cebda34d407556784b48c36003290d5463684f18eccfa4a7dfaa7ef2ea0d80f73530b7d1c234f883de21636306c1d1)
 (.leaf 0x35d22276f0f8a400564264df84f027f4f77df2e427bf466131)
) (.three (.leaf 0x2c7a25212593f9794981cdd97a2e1ae1c2edb89423f776a97d61cde6757209)
 (.leaf 0x145288e2428a55552371336896c23cc99ebb73c3da12cd31e00028105635c8d2adad13)
 (.leaf 0x25409405286166a312f7fac1c5967d119fe3b566fd9a5eb090afb9651f5c087e59eb9df998f775e02ed00725edfa1cba29592ff06b46569baf)
))) (.leaf 0x1d9ea7)
) (.two (.leaf 0x1d9ea7)
 (.leaf 0x8564ea97f093860fa5b959a)
) (.leaf 0x8b31e4a0c77c)
) (.three (.leaf 0x8b31e4c845f2)
 (.two (.three (.leaf 0x24c24d86c5c4cc8c5477cb0253bfc9a2b10d8acc1b2a34ed5022ea8a255b624acb98213517)
 (.two (.leaf 0xa6e54d6)
 (.leaf 0x1a6620db3f10cac8fc4b6)
) (.leaf 0x1e61544d8bc71d94f92243d67e5381ec8136ac0ae42a5d7a9625d6fcfc48df55c5700f9c5bddf28708dae7)
) (.three (.leaf 0x1e61544d89fad29b92e0639971fc4d57a82e0f26404f946200236950f71f3256df9ea72c356b794c9ca1a1)
 (.leaf 0x24c24d86c397dc40fdcfd4556fba8d61f6153302ef63ff22a68781162f1cae84f273c477f7)
 (.two (.leaf 0x47510a6139732305850369ece9d6c5e6ecf46a23bcba19e6ccdc553f8aafceb249889771551f567b24ef44bbcf585fdf5d1f1bfe8be1e95fcdd010cee77c6a683830b4728dfccd07a4598f1169f5ad85922a5)
 (.three (.leaf 0x17bef4ee3380b39a79e6f0c3f9b6e93aa4f1b8510fe6d6d98a5ec1e5febbcd559f7098adf)
 (.leaf 0x2c7a252113fd29cf6c4186542829ce6431acd6044177cf51acb277b83f6743)
 (.leaf 0xd4a94e1ec7122fff3ad50386341d5e9ffc02ced06b83a1d6ba843c90daf2a907e6551d5d1db2c07b433cdc)
)))) (.two (.three (.leaf 0xc0ea8a4c87b735ae289d87c40f4bf871e86b040921cc2cc9ddf0708fd3eb0a8f7417a1139b6919326072ce60bb9a0ae6a71efd37fdcfa7ea)
 (.two (.leaf 0xa5c403be9abc9df8bd5eb85ba68abe723285c5253e2cbd21dc5c936319a0e1bfc79380e1482d3e3ca0e66878ff7)
 (.three (.two (.leaf 0x4e3177c3b07579c5d8703141a2)
 (.leaf 0x2df84042cfe)
) (.leaf 0x3efe28935eebc8bbb07db5de6b62aa5e07625b5401af95ee5836a5cac4907f3eeafdcce435032e8e45002d8a1758db156db2d3784e0753d)
 (.leaf 0x2a756e7a28e99a7566222da36253aabe95c29d41c2348cff69a96cebe9cd49aafaae7da83907a3fc84b0425bf4dc464)
)) (.leaf 0x122121bd9f3d119181fbbc8a1f3e66ebdab3677ee954f72df6c8487419972882fbef56bd5220687114be0e73c0ef0297f6a868a3741bd208272a0525f53cf66bb3a49892f63b1381a392fbeb79e122daa8f241d9a)
) (.three (.leaf 0x4813f9121dc5df3538eae3417a3867343a97a1f2962bb)
 (.two (.leaf 0xa6e54d6)
 (.leaf 0x77f30e6c00ac91e278c3750ea71a9823c0d7c6)
) (.two (.leaf 0x198850e7150c3ca91489668c3)
 (.leaf 0xa6e54d6)
)))))
theorem ok5 : check c5 91 192=true := by decide +kernel

def c6 : Cover :=
(.leaf 0xf02ce70a6)

theorem ok6 : check c6 155 192=true := by decide +kernel

def c7 : Cover :=
(.three (.leaf 0xf02c8cc4c)
 (.two (.two (.three (.leaf 0x1f2891)
 (.leaf 0x1f2891)
 (.leaf 0x1f2891)
) (.three (.three (.two (.three (.leaf 0x45d7bc6745c5230eed09e8a60ba547eb5fcc7278f45e5e6c046245d9872324883b46466dc23b46e983040e06dde75be1043773ea329500637c8c33cd3a089)
 (.two (.leaf 0x2448d174ed0caa625cde44fb79244836881ee33ccff2b7af2268e46e)
 (.leaf 0x5ab2598)
) (.leaf 0x38f596931598ae4da94ca8c013c868882496d8ade8c5538ddbe7fba92cc3337b2d4d336f599425615508e2e2baa2f99e6)
) (.three (.leaf 0x3efe28e1e8128bd3b537bcdfd986eaacbf1a6e666ae17ed9ce1b0083e771906bf6c95aa3cc5350cfea58f69cd7d4fe6d9eb673295b31424)
 (.two (.three (.leaf 0x43e214307b2d25dbea84e74e01645807f2ba31a72f32f37ea904a2bc5e16a38e6d7a979a7867ed)
 (.leaf 0x1eed55ce8e1fd41cd73deb7ae960388d59c29bdbdd83d36d6715c055b02337adfc6676862372a965b6442fc552f5c346ae9e3b5a143efd099a10264458259611e9c2f2e9ad725d1b3f9797d1283b63257dcb52)
 (.leaf 0x486ed8f96dd37bc96f3cd094ab9cb3004d8230398a8de076d2658acbc7179b893ad24d4f3ecf2053befa2fe87e4f)
) (.leaf 0xc8516ee72d26f5d6245ef29160802fe3206f95cb58a5dd7b16e11c2bbb2eb708770e8e312773146)
) (.leaf 0x39b90ef22fe2c66945c46648ddf035d24060ed43aacaa16ea16386ff0e640db39f14288252eff4362249738e78a5c229466fc9f7d3e1ef0898865ba717ac817b8ae1d53d2)
)) (.two (.three (.leaf 0x1abc32b7df03c1cc7630fb03dc5458931f8c4505121ddedeb6a92f1b8a50e)
 (.two (.leaf 0x80540284441002e7060fa850854b04eb4b6be245a5d879c37340e431)
 (.leaf 0x2d12ef14a467ce044c2644c4b454075ad5d24068b63ba1a9f4f10038d41b8a0a761354ddcf62aa5b18e3e0d830c4570053ae4a)
) (.leaf 0xfabf17ae82a23c9ea081623f35b1091d12ef6877f96c56613bcc25b01e1393e)
) (.three (.leaf 0x155be22f868722124d240b266edadb509a7411394ec0fb330da4cb5bb4a511bd010cbca31365f)
 (.leaf 0x12941a7e88dfd125a42a63e71b498d86c95c5889c7a726edd81d23ffb944dde88bb2955800844858c7b3770ba90fc68b)
 (.two (.leaf 0x5ab2598)
 (.leaf 0x2448d174ed0caa625cde44fb79244836881ee33ccff2b7af2268e46e)
))) (.leaf 0x938742693560ea54b9cd22a8a11ce993ba2a4)
) (.three (.leaf 0x4a4f208782dbe4588a1)
 (.leaf 0x101501eae934656e585d313fe3baca39686bb8a4107508bc4253667d896b80127bf6ccab19e)
 (.two (.leaf 0x6fb9c3194a7297b23c4e6d0d42020795d19889e880b5d79f29247d30c1f322bb9c8bcd8a63e)
 (.three (.two (.leaf 0x5ab2598)
 (.leaf 0x8841c7d5519b7ae2b7104c5a95d35f8589284876d8adc071c4bd0060c4a9a5425b5d2a4db0886e7cda045)
) (.leaf 0x130952a52dfcd44e4cbdbdd)
 (.leaf 0x13925d184ffb267f1b511998e1bdf0bc884343f690d0ee386220c69140e9e1cc21291afcf7deb17651a67c70628c9c96bf4add9)
))) (.two (.three (.three (.leaf 0x5348704dde95feee61957708e3bf94eed0e40d9c61ad33cc476e73b2d31d44aa02de034a5)
 (.two (.leaf 0x5ab2598)
 (.leaf 0xff5f74cc17e15abc1571b495f0e2bcea7aee88e31c8924eba7f7486e9df9babef91b4d6721)
) (.leaf 0x45df99ce31161015f)
) (.leaf 0x40674ad2287ddcdacbf75abeffe4189d769622e586cad5d98197fa756a650c5063a03db8fa19b76d31e08a981f2cd85ce2f625ad77554116ee76a0fc632018fde1e9a9da39ad11ec2c313eb)
 (.three (.two (.leaf 0x2448d174ed0caa625cde44fb79244836881ee33ccff2b7af2268e46e)
 (.leaf 0x5ab2598)
) (.leaf 0x2e41825c7bd34c65edd944d3c3dc6fb29bcfe503ef93d7ae900c06387894f5320454226e5f48045b4135d66403c51479bf)
 (.leaf 0x8951a2d914a1887bad86f5c4f7ddbbd3a00dbda393b137a60b975d9f4fa54608b685cc4ab3eb2eeabd7afc0ea96b1c4b5f710b87bf4bc05cde96169edd0badc9098bcae3a0349c3176c3c0bbd2811ee01bbf01e944eb3792566db0fe7d66a0a399c28e8782e4d71df2879f85ea224ac7fb1be90961991e079294ed524b941e9e)
)) (.three (.three (.two (.leaf 0x29e72611c01f8b67ef89ac24f9d3e7675b57916f2c981583451d748)
 (.three (.leaf 0x6a0f1a5bcd903d98f57f2075b75fa92f3a0f5edb1ff200ea04d376323e9071c169eb)
 (.leaf 0x1e61544d41d5d259c68f265834837a1e665cccddef81f879c9832f185a1a4e547532717ca22364e61959bb)
 (.leaf 0x1896f37a430769cd98a232e3551b619ada52529af7bbeaa35f83cd2535)
)) (.leaf 0x6703ebd161e5f3b9adf9135b7757ffa77737d4e1ccbb9f5a909a84d3b7129b9979fb22195a21d19d8d01dc4d9be857ad0c48a)
 (.two (.leaf 0x54ea2f9b3cf16e84e9c0d6049c37d619ad8319e6b094a365fe1adb38c9850cb097e3a2571b58bbb89ad6f2bef549422)
 (.leaf 0x2e8f57b894664c18eba26f5c256c3a18d9d3a9e2140f7205878b2f3cd0f5e7fbab0c6a615724c5c43ebcf0193d70736f937530dccef61c6e503de95c9793a2204533e276f8ca972c7e4570b5bb749ef734f9649a1d4643dced8133da44df6972536bb5443d682d410b768a3b66e0f7)
)) (.three (.leaf 0x45df99ce318f035f5)
 (.leaf 0x5348704dde95feee6195772852f9e7e504df568d98b038b37a6f32955883f662861ad4fab)
 (.leaf 0x11e944b9a062b07d1c10d46ff4d7490c51b703aef8afc3eb9b792da9dade949751086999df73a207cf40fa52672d88c9217ac88b4b5d0c49259e9bc108b30e220)
) (.three (.leaf 0x3963f223ea7b57e1db1b0e59dbe136df4c0c4cd81b956d50160138c4287e9df345af9064602b224de109ab7a655cda577)
 (.leaf 0x20e904b587ca7ce74588dc25355951095d5b65a507d1379c2503cf668847)
 (.leaf 0x6706b4c28b7bfad5930d1274de99280c2b076af714d5e12ef73f1b545a8de7457e77a6351a3117459c9e957d3273a14f3ac14)
))))) (.leaf 0x43b12)
) (.two (.leaf 0x43b12)
 (.three (.two (.leaf 0x1f2891)
 (.three (.leaf 0x24c24d866c62c88f9d0c4d6fe29cd9720047a7500c4d055ff79da904c192c50c6f2b01394b)
 (.two (.leaf 0x158c25919bd7b0bd52a0c2075a7dfa7c283909c1072f21aadbcf96d1e24052ff14b2733de55ff)
 (.leaf 0x68e64a65cf21d053d5d2a3a60baba90d74d149548e5d222448a678b748d71dbf736130e4422d54e2158ed0f3a383894869602b57bdf9a640853bf06e4d2944b45ae3370445c74aea7ad2351f33c8cbba868bf8edbc8e91ae7f2a0)
) (.two (.three (.leaf 0x413797d8b60abe99e7a716a6ce1055cd965682a4fb02b74b7e2cd503793b556daddbe24b41647e5c45070dc71c638fb78c823862107)
 (.leaf 0x29380ecc1f87580831e67a4f5dbadfcaf542cb0b0119)
 (.leaf 0x6e917a9e923a0dc73)
) (.leaf 0x158c25919bd7b0bd52a0c2075a7dfa7c283909c1072f21aadbcf96d1e24052ff14b2733de55ff)
))) (.leaf 0x2b8eaaa48d3fd82de3398b)
 (.leaf 0x8b31e3c02008)
)))
theorem ok7 : check c7 59 64=true := by decide +kernel

def c8 : Cover :=
(.three (.two (.leaf 0x439ec)
 (.three (.two (.leaf 0x1f276b)
 (.two (.three (.three (.leaf 0x477c0cd9cd01338129f686977ad8a93079646d467464bd3749a0)
 (.leaf 0x57c3951e6c8f52dd497aa1c4706fb087c4e8b4cc1e1261aa168b8e01aa9172c9b3cb360faff05101)
 (.two (.leaf 0xa11d5da08002c89358cd41ada9466c30497a04e8b19e)
 (.leaf 0xc0cff1b219ef924dc7816afce21cf986149898e974f3073f26bbddd524a14bbfee7ad8bf3d0c886f03cd3e15bc5f88d823f5af4aae22895000f4af3f4e80aa7218358adac465b9a63)
)) (.three (.two (.leaf 0x58d1329aaa236349f27e0430c427dc606ea23d1316729b73172264cedcd061320159abed041ae6571022248c21932d28eab26df3b470c871cf843a77)
 (.leaf 0x167ab92493f5fba35af4fafbf277cbdf7268b1a714b128bcefba60cb6f492c7a63521f42189ef59a7acf)
) (.leaf 0x36c8dca2d108fb41bac232b1673f24a3c98753132d5cd78f6ffc2c51268df092bcd1817d9a45b686d2e6a5a9d71f73b218a633d7b52e51725ef24126bcb130038d)
 (.leaf 0x369501efb8071065f410765fc8cc54d33abc7d3a0225e981ffbfa6cf95905dccdbdf744c5a76dca59ad49d93bd46169bf0b46aa65caf2ad2bbf0c10d4ac8dcd2318a3f5726ae54e4d8462b3ae0f842f)
) (.three (.leaf 0x12819c5dd57a8661a58c740fc302705c2a7467998d110932829282ded8fb55b967a44c46917f3f2af00a3ef3d6722ffc83dcae8e75e7eafdb91ca29ecfcf2)
 (.leaf 0x6e917b503919a9195)
 (.leaf 0x30e19728169fdaf521268ffc5e7f02b600beda3e492c07d551c750cb4389580f2a912c41ec1b)
)) (.three (.three (.leaf 0x6e917b5038a0b5cff)
 (.leaf 0x30e19728169fdaf52126900ecba222f7729756b02e7b3ce13d8bae824f98e4485ba1afced901)
 (.leaf 0x15ac03ebddc3e12287f6107a58c71fee178c91f6cff4e7b007d0fa6b7ffb0a4e0d60c12a5359914eb5e24bf2716fd655c94494237f0f83cae6f3b)
) (.three (.two (.three (.leaf 0x16ce309220801e95b8e18f567f67173465dc078534450b90c0b4de2d1546515a20a3850daf072546ab66a9f446db14038d96e53a1e503341754ff2dce313)
 (.leaf 0x1bf813a34b2c610591a00a7db5799c349624064f81691248f349dd0bcd32f2e245b9560a7b43038ce1f5438470b807302a4726a93f7c9462eed40998b9dba26a752349713fd86f460f150bd6)
 (.leaf 0x2a7528fa0cd299a074d93305cfed3c8fc0bbccf4cc4e73b1ece35219e636e470ab5509ae97349cdd1adcec1e415b679)
) (.leaf 0x5ab2472)
) (.leaf 0x477c0cd9cd01338d95597140d4fbeffa280e8887d9a006979f84)
 (.leaf 0x2454396a6e04c1a14bbd2f418bdf1935bcfa592378ea295da6420b4fba111428b133ae0abeea6fa8ff65f69aaf093b2bf43e10e)
) (.three (.two (.leaf 0x5ab2472)
 (.leaf 0x31893957377e8c5bf7a116c46ad6ebfa299e345351ec7b303bbc658538b2cb42da0f4165966d16bd91936d94eb894a96b87512792940a2ca94f9)
) (.two (.leaf 0xb4ee8f2e5d1a3080175d91000079ef16ae2108f6078c41c75bfae48911aebaf49)
 (.leaf 0x5ab2472)
) (.leaf 0x31dfa03fc2eab2342bffba1f10072494)
)))) (.two (.three (.leaf 0x638fe3c783e04fcd13761)
 (.two (.leaf 0x43ab19388e02b25b64a614792a6eaa3ca70ae01b3c8535dc52983b7c9f28ee016fd53f58fd)
 (.three (.leaf 0x2a453a5ec1887f7026b0e514930cf62fe5360b96eaefe1adb42b1b0)
 (.leaf 0x2237331740d0e8e3908d59d7d33)
 (.leaf 0x7bb8b025798ea9684140d45b8692ceed1b8389b2d9ee5c0ac7ed644a2c344bfa33e23174b15f3c4cee2d86ab2)
)) (.two (.three (.leaf 0xbc1bff05619ec89fc09c4f9c16d05597)
 (.leaf 0x610bcae4a554cda1438cd3a8fa39fd841b78ea8de27ca8c18bdd99e387c0bbd1553a93169d33fe4e8f7a2083b798f9)
 (.two (.three (.leaf 0x2a768f00cb24f2a4709947df5b4db331d0de57bdd10f0cb2)
 (.leaf 0xbc147d2861fdbfbe7c6eeee8be830c09)
 (.leaf 0x4fda186ab56a7e02c1a0e20ed89b8e6b2faf85cafa81e0c10b83bfe1f0420c4d48)
) (.leaf 0x5ab2472)
)) (.three (.leaf 0x28bcd568f2c927b75ba87c6550a7b06d20ff74eaf9b47452c77f9cec699e42cfb09f71098cc77fd857f4864a7d1d3c988181763b1800d670948afc51dc1f46360bcb6c17e575e8ab5dc5b63c3f42e)
 (.leaf 0xbc1bff05619ec89fc09c4f9c1e5f8a2d)
 (.leaf 0x610bcae4a554cda1438cd3a8fa4e64fdce10a7de6e033ddba6f2e89bbe2d0d72386c486dc4726ff138791a68f70fff)
))) (.leaf 0x1f276b)
) (.leaf 0x8b3312d043d4)
)) (.leaf 0xf08f824b8)
 (.two (.leaf 0x439ec)
 (.three (.leaf 0x42668d8d17)
 (.two (.leaf 0x1f276b)
 (.two (.three (.leaf 0x244d35956056d034cab486e5ba0ca5ce4652af07aa7433d36ab8cc3be2aa96497be00fd8fe1ee28f74724413c37c3fcadf63ef5)
 (.leaf 0x12bd5ebd2a0a383767688b089b3c4ae29651462d675cf90e5fdc2b1d0debe3b00671be1595d404c03b832495e4feeb40)
 (.leaf 0x18cbbecedca6ee04d96e100bb26a25004d6e44266dc74873237a9a4d04d4f651606afb63d829edd5fe9edc11f31a096b2abe10f645656b2d3da5b2b376dc54d)
) (.three (.three (.leaf 0x253f893e2211ba87561f20af8df54ccfcf5f0410283b793835b705a8caab370a0cfc8577862a811940973bec70fba865de4fdba270bb4fcde0)
 (.leaf 0x16ac05079de0312ea00c962b45941fe6c0ae9c6b10d1acb03c70840f47804a4efa7709e6364a81de11d9)
 (.leaf 0x1e84801f3d8710e180182b2faca041096e9fd31374a2d4c6ff0b1557ba179f0e612aca30cbe84bcb903349949fd3a88e4b3165a9140c332ae650058db9ccc0)
) (.three (.leaf 0x10ebdcf18796b66d8059c0483a79691353f6c536be198e5c00e9727297a5fe81cc2bfd461a71c355cf)
 (.leaf 0x3025926df24040606223b75bf77f4516329398f94be7b8ec79c2ccb7f668de7e0a54f)
 (.leaf 0x9d8d63093233e1797d8cf04cf2d6420cf84e941bfc332841eb1aab81b2a49bb9443651e8cac4e06a2462)
) (.leaf 0x7215c54e8ef92314f52a927ae8c45d48a2e2d8a987c57c8966ded50e24bf56e261a208faed499e06d897339c090a8da4b2aabd5c56a0f071ac6)
))) (.two (.two (.three (.leaf 0x4168e5db9d0b74f81afca7523fe750cc24e6b0c31391d492b41b68c82715958914fd7a5a1a951b)
 (.three (.leaf 0x6450ddebb5da65ca7e854)
 (.leaf 0x1b11ad6392fd5f1fae659eaa92e91128)
 (.leaf 0x6ec0202137980507b)
) (.three (.leaf 0x566ea2d3119f6aad8cf1394297990d60e62c82d3e378dd32db806965c1ed5f3aad8cfbd3a)
 (.two (.leaf 0x5ab2472)
 (.leaf 0xafbd54996c5736562ba627cd8cc886fcb6b86655d9dce1f8a4ffd3ccf8d9c8e35840f724a0a0c29349091f823939b4fdb9)
) (.leaf 0x2a4315b0f9b3519d6d62a001a5aab893f8e1bd723fc0045646f8dfa)
)) (.three (.leaf 0x18cbbecedca6ee04d96e100bb26a25004d6e44266dc74873237a9a4d04d4f651606afb63d829edd5fe9edc11f31a096b2abe10f645656b2d3da5b2b376dc54d)
 (.leaf 0x74e1a7273dca6b8203a38c1569b5063bc2c63b5cd5)
 (.leaf 0x2138fca729a3a8e87f52777fac0c379367bebd4f7d16021200c2405f5d8857936bb3a24d3c4c2f699709d1485a1fd59d37860cbf485f5c358640f533adb24406f)
)) (.leaf 0x1f276b)
))))
theorem ok8 : check c8 7 64=true := by decide +kernel

def c9 : Cover :=
(.two (.three (.leaf 0x1d9d81)
 (.leaf 0x1d9d81)
 (.leaf 0x1d9d81)
) (.three (.two (.three (.three (.leaf 0xb410f12d7ac3ea334e1f1737b)
 (.leaf 0x315415fbf4866f179caa88085bc2fcaf332f43ab8a88c8e5819cd24c8239f0e74b22904e9458c90c1f696238fa47e31102569f89ed509ef07bc191108299386e8c3b720c3db391e22)
 (.leaf 0xf8f9f7d223cc50e38f43f5f31d9a34fdc4957ed42904c8107c2646823421aa35741cfc097ac50638282e899a6095ef099be9b9258834ed1b9770de67dd2b4048d029941e992624a9e91)
) (.three (.leaf 0x116b334524e6a4179dfa938b6bf85af8b1f6e2208edc0284b)
 (.leaf 0xa5f198e7199c68303f246eddadf29874d35959f6daa7fa4a9fa7b10ae25c887a3c18156e72fd77618516b196601113163635e80b2e45d08e5af74f5dc23918e09fd71ce47680630db9ee0ce28ad092b84f0a48f8ad846c23fee61f3e56343befbad4279b0e26edf284c4928f476847fe194becbb9ac02013c4ac)
 (.leaf 0x5466886a9ccc957420f88040ee250d09b06dee37cb94c0c87755a1c072770ae0ae53a8848c969777de6b6b101ba8d46e0a026fecdfcd459cd)
) (.three (.two (.leaf 0x5a99a88)
 (.leaf 0x15638dafec0e401906f27660c87ec73364fd22e84d865c76dbb0b4bcc1203d50c99a8d5d2d64e)
) (.leaf 0x18eb432f822c664fceee5740efd1bc3fdd9b456718f19a9556585280809af329f298bb5f8b10cdcdaba58110662e30cab9)
 (.two (.leaf 0x5a99a88)
 (.leaf 0xd77dd0c9d1068c4e415203f4e4d75f3a004c861a34397470b3063bf190e35e8332d58469d5d1ef5c8c8721ff37ad9e0902eaf165b87c15bd828fa00e2ecd3e)
))) (.three (.three (.leaf 0x98b9196dad75efd624e3d36e753aded73)
 (.two (.leaf 0xf15e16083ad3200ad3efd47f8220f22cb706a9243825fdf78)
 (.leaf 0x239af24b4dc54c7dfb1e55bac6cf3841546f8445ced2e2bb48d6fca466ffd4d0b6108035c172e0c594526a8e99425a520e8154a6b0cfb50699f64b3f9072a023eb1779c5194c618bfcc)
) (.two (.leaf 0x39b8d5735b7394086cb134ff2d39f3b0b2cb1b6d0b4ac9624fa167be4bfce1a9f174b6303c26b4618f40ebd579a84e0aaf24adf556030faade6d4079db8a37bf23fd7772a)
 (.leaf 0x872f27ce15d5cc80e2c28e3f769fe55f2b9b3062fbdf685c69f18b7dc972a91)
)) (.three (.leaf 0x8207c16ef03941b9353a7ab8aa49219fe6e2ebefe7c4dae6410535eab311c00b61f00dd9b5554e956d9ef0b41420d926)
 (.leaf 0xb410f12d7ac3ea334e980a811)
 (.leaf 0x79a66abe19abb9879a83a3054d1b57375efbb9772fe0c57108e545f81bb5c4cd563e4d9858b9b7564f11b01fddd24cf16ab88116e8048ed58a5681ca06c37cf4fbf0bd009f3a2acc5aaa84c9844a5e5c61)
) (.three (.leaf 0x3006ac862d6353066db195987b8a1e0a6b432d5df25647a617ef083f035252d6b)
 (.leaf 0x116b334524e6a4172f4980eeacc014f2977e9d337f20cbb07)
 (.leaf 0x2639b5d8c8b7f956768bac3ba7c44f07857ff21d0bf03aad514223eee5d5db3b6c21ff3d4a1ad527991053e100d16b3806e7a203df44a8)
))) (.two (.three (.three (.leaf 0x11ac8ddec78e000d45d9b2bf9acf59e27ca771f94bbc47c3daa0be54db2f3ad65c1147771e07abaf7d2c028f7)
 (.leaf 0x30d203959f9099eddb4111e531a40fa7fe5b098dbd354bb74c731163f480c5265da4806625a6)
 (.leaf 0xbc1476bbad98f8a6eb53e2b96d8c6d41)
) (.three (.leaf 0xfae96600ed210ac1e0f0c99ec092b37f86301f5ba4d35e9fd08e34fd5db9dcc)
 (.leaf 0x1f924379fee842f28638e68ae92817259b57e5e427b7c0b6c0ba771645e04105246fa58c2f77dbfb2c0da3fb7b7ced8771607da9b9c3f01f7d666c8147)
 (.leaf 0x3e29182cde11c79e6a8665310003d03e1ba552f8bc4e96cf8eb1b114fe22938d9a56278)
) (.three (.two (.leaf 0x1240be4c00f9f82ee02611276ff8c05f318f62)
 (.leaf 0x61a2526a8d95730526db329609a480c8025285151152334a88dcb8f5404c7cecf43899251723)
) (.two (.leaf 0x5999f91b98cbc46fc28711cc045d8dabaea5a34715e8278e3646d40b17e7e3ef09f7949f5e98818653cdfb3619a0887c429c4f6198ee2c034ef40ff5)
 (.leaf 0x872f27ce1578bf90e469c173b95e7287b82d9e909e93c124dfd0660314e4817)
) (.leaf 0x853b2c0587ebac5c6cb6f4b)
)) (.three (.three (.two (.leaf 0x5a99a88)
 (.leaf 0x27dec26c96bfe9395fff23cc70284059c0c0ba0a66959048)
) (.leaf 0x853b2c0587ebac5bf3c3ab5)
 (.two (.leaf 0x5a99a88)
 (.leaf 0x465d56404dd31fb5c92935c260edf8ec3333fe3dbf036e707f796ede494fd5bbe344cca5d604089276f3d8cb27684a38861a30b9ea054e648168e2e08b6eb)
)) (.three (.leaf 0xbc1476bbad98f8a6eb53e2b965fd38ab)
 (.leaf 0x11ac8ddec78e000db6070589f9bc04eb253a6bc47ae69c7d5a43714c3caaf82e4c625c69b636b05b1b47dcb11)
 (.leaf 0x2f0433a7fffd2a09cd6f897309c1362a5cc33edd71943acc39ab87f485bac76747b6fa8b34f8e8bd5bc135b3c42765782c0212590456d)
) (.three (.leaf 0x3e29182cde11c79ff58a06347afc615cdb2bd72a35591df83c435a8277997132aceff2c)
 (.two (.three (.leaf 0x1c473de6fb941cc69a6da8d5b006a7408773b88)
 (.leaf 0x524c426028499623bb581dd093fc1f7e0)
 (.leaf 0x55240fe0900f5ec2c07ace7492e7eaf20570573298678a17875628a2c3982d9fda7a9be1e65da891abb971c456b468f03083c478246134e76)
) (.leaf 0x5a99a88)
) (.two (.leaf 0x5a99a88)
 (.leaf 0x8e47d06c7c8613bcdc8e188bf6a9fa42547a6f7a2b1c7a0ee805c2012e411ef9fc4127)
)))) (.three (.leaf 0x5248bf6e09110f92fe867db122e78138a)
 (.two (.three (.leaf 0x108d90d94949011fa82d01e1924fe93d4918058bce)
 (.leaf 0x3ae3e125f2003f4819a03eee4b8b8dea1556b3a725c39d27a7d2eb7c752db174c16fabacce48d450deafcf220eb23)
 (.leaf 0x227f4efcc520ebec034cfe1f1276d25ab0ec39291e9dd7fcac692b0f35c75449b939e0dd7272a6906484bc2a9bc77e95)
) (.three (.leaf 0x3f0112bf0045134f0d97c8207286cf1dba37c8c269112ed1c9fdc0eef2008252d93168830e6bd67f485e905e63185492030b6c6ac21b04a)
 (.leaf 0x108d90d949490120115da665301e6ab9f4355b92b2)
 (.leaf 0x1e26af8ad786809df1225fb4efdc76143975a6e56c0ac7f7e3661b6d66772ecd42f5fbe750cb72f6b30d74)
)) (.leaf 0x9b703fe402a5c0aafc5ad55b9749d853231932f065c2)
)))
theorem ok9 : check c9 39 384=true := by decide +kernel

def c10 : Cover :=
(.three (.three (.leaf 0x26295de1474b4f50a3bc63cc617fe83fbf)
 (.two (.leaf 0xa6e53b0)
 (.three (.leaf 0x7af643a8164e61cf5b27bd462a6bb941e9eee4aa93)
 (.leaf 0x2ad6712e29c182b608607c53822a43559bbd77505765fb19b5395b18a2157239cfccf8f4f7df8fe89daf3e25c2c13f3)
 (.leaf 0x3834756c3ba5386da0fd7f570b1871d3c61c42168f5c4723a2119fb80)
)) (.leaf 0x4813fb08b793523585f099a2e25eed4a0b6844b19ac43)
) (.two (.three (.leaf 0xa6e53b0)
 (.leaf 0xa6e53b0)
 (.leaf 0xa6e53b0)
) (.three (.three (.leaf 0x6b773b7a0a1f3d1e2a1039e11c02cbe74a7b848a193b23c87190ee4847db6e1756c72f59ebc85d7518b79360fbe90b9e7b499ba56c83)
 (.leaf 0x8704da2423a505aed9a3f6c3cbe35985e6e6dbe46780339b3f07aa1b3ddbcac)
 (.leaf 0x8164a669d1151ed7afbb55226e419b8d69fbe4586e408093c)
) (.three (.leaf 0x1ad598f3cb6ebf3564309169ef0d9256)
 (.two (.leaf 0x1679d872095874adba7f5f614599de1402ccd598fc96dc0be12d7f4f351b4414464132497a52187116c3)
 (.leaf 0x4b4dce29259cf58cf12cbdc718d0f083254f00399b0fb894c71ba9b9849)
) (.leaf 0x28b561429caf5d374e3882ea49284ccb4b21b2fb20698f8a86f7738dda363273e4c27db3fe01bfcdae5f2cc0)
) (.three (.leaf 0xbff9cf575458ba121da79e184214c9570168afad9f16f9fae4873da384f3d929d)
 (.leaf 0xb410f12d7ac3ea3361886079d)
 (.leaf 0x8be786deeb6fc90dc57f7d177c62309f0afea4e7bf9082e139e4b09b7d99f00dff5909dda486143c3562c1d837b8c62d2c7a3977bdb1d7494565d7c566f0984e2de8185d81eef79)
))) (.two (.three (.three (.leaf 0x853b2c0587ebac6f5d0ced7)
 (.leaf 0x52ea708a66cd57850ca9f6037b4d7ba9a)
 (.leaf 0xd49520c8bccb5d077e59373ca9860b9f2d7bdc6b639c15d85d060254d219e6774dee21907eecd24)
) (.three (.leaf 0x832124fd63b0bbc5fa0b8a3eff2b85fb3ea957aaaab1797d31ec84a805d635a5252cb32b1d0f1becdc021f346)
 (.leaf 0x24bed0afb724fb9d77ad1542a4a5fa89a744ef56d780067973135b25024f38fdd40)
 (.leaf 0xbc1476bbad98f8a6eb53e2bac7dd3fcb)
) (.three (.leaf 0x2c167b7983cd67f4a3f72ba596ceefeaf470de32301433651d9aeb5dd82ddd)
 (.leaf 0x17569ccc23d424fb334a862857027ccff80b7ba21c8613a5037)
 (.leaf 0x12bb9791e9ab8889ff0c341932ab4e1d294fcd1c10a56c2f9547bc3d3d02f4ae0dd4fa58140a3fefbe50e53e1)
)) (.three (.leaf 0xa6e53b0)
 (.leaf 0xa6e53b0)
 (.leaf 0xa6e53b0)
)))
theorem ok10 : check c10 231 768=true := by decide +kernel

def c11 : Cover :=
(.three (.two (.three (.three (.leaf 0xa5cb1483479e0fae37eb919af81a2224218c9766acae3cb403c4ebb8b9fd83209911454211d07a312fca299de65)
 (.leaf 0xbf202930dc97718bd48bc6d22386f2b68da63484ed5e8c291e7d7b)
 (.leaf 0x908fe7c1fd7468a1dc55ab5774cd59dcb2a143b1d8a05d49115aa794cb6cf2b52cca9f0fd9774eed7f05a7b8f919)
) (.three (.leaf 0x1367a0a2b8862c6e54ac71458241aab567d9844eaf978)
 (.two (.leaf 0x2df84042bd8)
 (.three (.leaf 0x9500c64e4da74f410c6a030257780a7741fa4)
 (.leaf 0x108d713d85883e457d5783c7d87f6af107ce731a60)
 (.leaf 0x416be303389c6df1f85b103e8e90064350da342018201e1cc4cd9a2954a7d5f0578bf2b4ff50fb)
)) (.leaf 0x853b2c0587ebac720d0dc0b)
) (.three (.leaf 0xaeea4d2c4f21e0eda917656a0f301783a1c03fe5486020c528218da62a61868d1d0ffe667787f11f)
 (.two (.leaf 0x23ffeab9ec3a4797f30b0e65c9ccc0a14a)
 (.leaf 0x2df84042bd8)
) (.leaf 0x1b31c67f57fff3b9729e06d22d5ac8106155fc9fe072de0ca9116fe99a4c87c8657c52cc)
)) (.three (.three (.two (.leaf 0x2a47e05f1a271b5a91126f4b9d9984bff6350b82c0a938dabbde1741af21f7cc18d0d1925f11c)
 (.leaf 0x2b150c874ef0a2ea61e3ce8931833fe9befbefadb9cd458c04f7cefdb86a83e28e5be7accd2f176a54abffbd67988aa13b71c29dc6ca5e236c80f2fd2493635679ccf3b)
) (.leaf 0x1b31c67f57fff3b9729e06d22d5ac810d5d1275abec942e792a099533aa2f91a83ad499c)
 (.leaf 0xaf4267860bb47cd958754cb8381c119b29020d1419589abcdfb40e6c6eff2ca57e2403cb05ebe14b)
) (.three (.leaf 0x90d8b83e381e65ee1e1bf3f1465a80f2164c3a16334ec5ad5813ab7fffaa7a16c73d71c886628ab2d79b203ae70f)
 (.leaf 0x169c2be91edac9bd7b97f2ff8a1aa1a5c2e413f9307efe4b091c169a36623c804d)
 (.leaf 0xbf806dd37aa970bd63ee7f4b628b68194027072b725aef48f14621)
) (.three (.leaf 0x853b2c0587ebac7286010a1)
 (.leaf 0x1367a0a2b870fc89c4abd7801b1699b036796acb93354)
 (.leaf 0x71bfdea116ffa6cda1ab92fec9a4c09d51975341740c8cba922ac4962db7a3cdcc1b2dbb7b7bca1497382d2ab24693026)
))) (.three (.leaf 0x2dc744067922c555a52c58c28c440)
 (.leaf 0x6045fe56d85dba390964cf80da6c701746fe)
 (.two (.three (.leaf 0xb6a595e62afaad4d9854e1936ce547097bb2c27a5c09493266c78cf4add3bae46d80f0bec8541a6fe3509d17b5f10566477a4950edffc68a9278843418e17a12d16b4c)
 (.leaf 0x3b6c5d400d5fa0dcc8db189bfe52d7a02663788980993d)
 (.leaf 0x8bad6ef25492c0b5a5136fff9ae24de61845f5e56c5fa1f50d36a7dddb3)
) (.three (.two (.leaf 0x2df84042bd8)
 (.leaf 0x2ecc5d1a8f1877162eb51441b95e150e59c4caa782fed3eff873af58be59ccd42a638)
) (.leaf 0x437228811b0a62d859f3796295495e507f7f8a6fd1398e045043da9c12611899c4630992b62bf6c4352bc3a7609a12ee41b45e243e5b63182977331358806c1391c7255dc15d)
 (.leaf 0x3b4e7dfddb0d45e2d17a93b571f99c467b22818735bb57)
))) (.two (.three (.three (.leaf 0x508722b3384cb3235ba3d79698346e9dbfa4d85ccb97247774c978ddc06fc3a4d539d64cb51e4a13f1e6fd65)
 (.leaf 0xb410f12d7ac3ea336438614d1)
 (.two (.leaf 0x4b09e5c61505450a343d20d2b17f2479e1b1fc6d035bef4529f73fd26d5e522b714f6b0c52d26156a7dbb76f495d62cc84d6218629a3b84f0f583aae760dccfd9412d8782e231325457c341ac144f03fa91f6684f738)
 (.leaf 0x2df84042bd8)
)) (.three (.leaf 0x6be50f7de6c81566387e630856fb43911c9df64b5bf2bae1124c9ff38fb5c578aaf8d7b65649122a214ca0746b)
 (.leaf 0x18900ec0c7a007aa4efa6075323312b2b93c8c0e4f6064df727aa232f9)
 (.leaf 0x37012f267244537f395acb32191a684a2b4e0a8057248bee80b6f6c1d804116806750f8d25889586cd28f7f11e21617fe4cdfdd4e0bed0d7)
) (.three (.leaf 0xaeea4d2c4f21e0eda9176364cca0d843b1f1cf61da8fcce7db816d39ee7fbe3975ed980e5372b719)
 (.two (.leaf 0x2df84042bd8)
 (.leaf 0x756c3c007b583401d0bd9648368213807dcad5c1cb90c451338add20c25843d3994710104bfdab8c6a)
) (.leaf 0xdbc2ee88cca13d28f35e1f32bd871cabcc6)
)) (.three (.three (.leaf 0x1588cbe5c825eb4fd9f7aec55b93f3c7e31d4afa667ef665ac67c18e0647bfe8bb00f736c8f16021252c1ee78ae0a52f9bbce8303a7cf296270b3ae50f24ae97bf37e939b54769f3e44f78d3d135e87038dcaa1c65be80cd85ed3978fe77c713aac6f221841231a90bfd)
 (.leaf 0xdc319f9b6960756ef9789777aa97c9c9336)
 (.leaf 0xaf4267860bb47cd958754ab2f58cd25b39339c90ab8889153d55efe0bbffcae7073be9c415879f99)
) (.three (.leaf 0x26ad701b21885f2f08eb0bc0ed2852ece860ab9fa5b4f5c60ace708d53d920fd1190daad25d6fbac7)
 (.leaf 0x10e00ae744d77a2fda2059f43e6fe4fa56fcee0287b0df10063add5c1dc28d29)
 (.leaf 0xb410f12d7ac3ea3364b154967)
) (.three (.leaf 0x371ce3b465cee8d46529bf04aaf3f706709d5e671ddfeb69969f21b2926a6bfa3a321f0a0578fa056217e7ea7c1a1f5cf164632baa53e70d)
 (.leaf 0x24a799654a15a7fa0045565484e0bf6de85ec356ef27d3b036ddf6b2)
 (.leaf 0x18900ec0c7a007aa4efa6075391e23dc8530106eb107e92e4385740969)
))))
theorem ok11 : check c11 615 768=true := by decide +kernel

def c12 : Cover :=
(.two (.three (.leaf 0x8b3313d869be)
 (.leaf 0x1d1fcfd6528)
 (.two (.three (.two (.three (.leaf 0x610bcae4a554cda1438cd3a914528388c52d6b46800d5cd50826d43444c0c2c62a14919ff74d7183b2ae181767ade3)
 (.leaf 0x2bec4fbcf7f14f6fabac1f8d708dad4582e4e42fa861fe5bf91b229cf6a69721e4aedcf707335f770bcc2c1572b)
 (.leaf 0x1d097a61c151ae55cbd0d025ea893672558a735cc5e1dcb751331b29ef5bf937c68738f78e0db0b09804eafa856ad729c76ba6691f7dac97229d070)
) (.three (.leaf 0x1d097a61c151ae55cbd0d025ea8916971f30c8fdf4851667bafbbae30fbaa4d515440d94c44b04bc59b9893601169ef7835900a9ae3d1fe81f24244)
 (.leaf 0x610bcae4a554cda1438cd3a91466eb0277c528970b93f1ef233c22ec7b2d14670d4646f71e8be3265bad11ed88bbbd)
 (.leaf 0x2b333f277798ff72a54cdac2eab69aa684251a65284b86a51ea34258332ef0e83b38b89100c779537abab2eba380669910c8701e43303fad9a12e)
)) (.two (.three (.leaf 0xbf202930de686cd3b7d8c6a1b9cfdce0f89e8248168dced1d94429)
 (.two (.leaf 0x2df84042bd8)
 (.leaf 0x3a5c887523bdaee383c8682f)
) (.leaf 0x47c24371800718d1ef092eb15acdec4e8e)
) (.three (.leaf 0x47e6685d74843ade5984c3adbd23ea961e)
 (.leaf 0xe26fed9c4e4aa4cbd5a6bec55f60f64aebe40ce0af1677bff)
 (.two (.leaf 0x30e19749cc00e22786a458d37affc86af77fbebb4b876470b114fbb8a70cb930788e20bcc3c3)
 (.leaf 0x4f24d3a9818435e0d873d71f6f6e679c91aecb4426e6c36ac057fec256e3ab1a88)
))) (.leaf 0x2805c748aeed8be8e2a6937e4e846a)
) (.three (.leaf 0xef2aff6086c315fbd32f9cca8a3)
 (.two (.three (.leaf 0xbc13433a9de1bac968d287d107d0019f)
 (.leaf 0x1d097a61c151ae55cbd0d025ea886161bb7be1f339a739fcc83f123f49855dc19ca16694b301a34413ba0e25c0a68f59a51d58b2db1b42171248910)
 (.leaf 0x610bcae4a554cda1438cd3a914ef633db7dd4954aa1eb940a6818136ea9a470858a7cedaeafc7cb7334ec8a266cacd)
) (.leaf 0xa6e53b0)
) (.two (.leaf 0xa6e53b0)
 (.leaf 0x130e8a99303deff395058c0)
)))) (.three (.two (.leaf 0x1d9d81)
 (.three (.leaf 0x638fe3c783e052e4a7a07)
 (.two (.leaf 0x10489ece62e35a187e4dd78d661e3ef)
 (.leaf 0x5b00f791da0b321de3b9bd8cb4624efd04682117b5dd691)
) (.two (.three (.leaf 0x610bcae4a554cda1438cd3a91098227fd28687dee846f484550381662cd5f022eab34710ad1aea8d8ac6843e0619db)
 (.leaf 0xbc13433a9de1bac968d287cfa5effa7f)
 (.two (.three (.leaf 0x91f316245c17a7b23b0837f69be72a88a068b6eadc8605c01b3b31b14ed39394c82a848058373262eb1cf5a4f0871601464696c1857fec53c92065db1ad986c43fef)
 (.leaf 0x37e6400afe163c2c0e263e4b0c598abe156f5f3)
 (.leaf 0xbbd88f23de62ed778ad6d19c43894081)
) (.leaf 0x5a99a88)
)) (.leaf 0x18eb5c0370d06bdb9d422fbc826afc815f39209288735e70800c705e20e597a7e4b95479f41be28e829d4add7cadb81f24)
))) (.leaf 0x8b3313b0eb48)
 (.leaf 0x1d1fcd5e6b2)
))
theorem ok12 : check c12 103 192=true := by decide +kernel

def c13 : Cover :=
(.leaf 0xf08fdc912)

theorem ok13 : check c13 167 192=true := by decide +kernel

def c14 : Cover :=
(.leaf 0x161b)

theorem ok14 : check c14 23 32=true := by decide +kernel

def c15 : Cover :=
(.leaf 0x7c904)

theorem ok15 : check c15 15 64=true := by decide +kernel

def c16 : Cover :=
(.leaf 0xf09dff266)

theorem ok16 : check c16 47 192=true := by decide +kernel

def c17 : Cover :=
(.two (.three (.three (.three (.leaf 0x797a2732a2b5e4b0b0331c044c40fbe44a0f2b3c42cb6c2a9c13e47125862ca17e5ef638a87bdd)
 (.two (.leaf 0x61104e014c858c377df59eb8ee8595940a1a3e5dbf130eaf5c075b9915ca55f1593308544da778d59b5f0f5399c990)
 (.three (.leaf 0x1d6d39e594200a821cbc6d2a1009899e183eaf5221d79e04abcf16b12cd2c59a846770eaec2c9b57f8baeadc2f1f086722619a53d0b988c3f27f5df78d4e534a011eed81283afae243067d3a53101bf)
 (.leaf 0x3855c736c7a9fcc2fa39eaed93878ae27235a3800526570789650524d3273d76b654ea8d2b70986a26d5c98256c1fab573178e70a661efa9dbc839b7aba9b1596b184bd8964cf4e58359352426b9b1bfde3a96fd4882193a473bc28b77339fe0ef1aec08a4b3a92a04)
 (.leaf 0x10eca5d45f764b19a9264aa51aa56624f7fd5776c98469b5f37ae790778c1960149cc352057088859e)
)) (.two (.leaf 0x12d916aa23eab35b5f40f241310612a62ee6bb1e3ff6148cb808e247ca2fa03e4b38b5890ea0e39694d391dec32038e948574232b4448ad868ac9470c44c4c643490dcc8)
 (.leaf 0x26b1d3ee634a0278df69699530ec0fb98d47682994887a464f8936d58a905891482d974e3056cc9f4d1bc3dacbfc50d17db6be1)
)) (.leaf 0xb2896ad25f9f05d6360124916)
 (.leaf 0x44011bf3c128844ace7616fe3013c5b9459c0142e015d)
) (.three (.three (.two (.three (.leaf 0x609952e31213cc20980bbf51804075facb5cfd5159725107777320)
 (.leaf 0x522ebe9fa7b019574fbdcea6df4dca63f)
 (.leaf 0x408e2f7e9e712fa7729bbb557ef5c37bd9eaf3)
) (.three (.leaf 0x408e2f7e9e712fa7729bbb557ef5c3b0c45b0d)
 (.leaf 0x1b3a795b4820f6e95b93dbefd55d0aabf18b3b2614e1cf34d0cd5cc0e451ca20c0c6d327)
 (.leaf 0x522ebe9fa7b019574fbdcea6e29c71659)
)) (.leaf 0x9f77c2a0e0e04c7be79fe6382ca03c54f25b6f2760059602f308e84544bc83a8a661e970d370411b88ab3cd94abb44d5ed4c49d968a84a7891705d6d982a)
 (.two (.three (.leaf 0x175e041d9550dd408347f400587d49b6d778a976f87fa1271af)
 (.leaf 0x119412bf8b9ed78f0be435757fb735c7c9632f01a9fdd1fdf26eabd6a712beb30bab72c)
 (.leaf 0xa4ddc3d67c7cc3b49e87596302d54f6643cea1eb59d0aeee38db00aff8f7464e423abe69a)
) (.leaf 0x1ff73dda3051af2af280e48a325c3d27e211bb07f4564a60d1b81b56ac04c92564219ffc26803df3e3d3f5ce1f816)
)) (.three (.leaf 0xb410f12d7ac3ea4cc27277fd1)
 (.leaf 0xbbdfea7a15a424891c993dd20b4c7acf)
 (.leaf 0x424997febf62da91fe4c78e9445ead1e9736d4bc9c321e9aeefc9efc07b9fb1c2de1f53fb15e15dba15a126656925843f920a290a1c4d8bbb87853)
) (.three (.leaf 0x14081347c64db30123910a3d5b8438)
 (.two (.leaf 0xcb0aa9398bcbe7ea4b4579f922c5e0a729a5b7f88234aea58d2ff870cb36ed300053d809e0370726daeb20bd43e8ec1d33ed52751fb80f9274f33e5)
 (.three (.leaf 0x58d4bf3fd052259fd83b7412e6c3cf09bc5af39b735c66762540d184c3f70fbef1fc96480d7c328814c285b65f72835a3bbfedda2771a5e6ecfb3185)
 (.leaf 0x1562a3a66023ce611ed764ae38262bfeab881c55435a9145d45a544f63d8b4033e95ca00797b1)
 (.leaf 0x6fba326a73ab653f725a0f97f97f3e2e5ae35a27c0b279b592b2d9d891f3ffffe3c3ce9d956)
)) (.leaf 0x6b98e70dfe6c96b6c371d05c164d446103d2ec55c761cc7e29ce9d1ea523771865cdeade20470168f489d102c0d27c16628d7e984add)
)) (.three (.leaf 0x7510bab50f20c16c7edfad7ac42cbb1f6324335be1951f197eaf079eab7f42b8927e79fd8d2539a8fa7e0f3a753432e0db1f5d27e200f38)
 (.three (.two (.leaf 0xb4eeba4340afa12d50511d83d3fa6f053cad75f53b956f7ad59cc5b96a782ac21)
 (.leaf 0x11e9441b796b84a8f33216193a855f222fc139bc1d04987f0473e27f1c6d842fc25cf94580191f963e74fabcee9d29c400418c927eb95bbd00d82ecde8f4e1d82)
) (.leaf 0x1434f0c9428e0c25f22c97d60b61ef)
 (.leaf 0x360f32d59270c3467935b59e2321be2bb4ac34db5d6346d0c95ad97d2509a75bfc22f170c92ee46dd075b7888a)
) (.three (.leaf 0x1f44d7fb3a60fa31548e4b8d1787f4faa515b66af2aefc364970b)
 (.leaf 0x6ec0203ed0a3ce7d7)
 (.leaf 0x1284cc4daa4e08e979442f9f515c6eeb03ff9758d74a8605e98b537251ffadf7cdc4116a7fd94d8ca35174040571ecc77e0f5d8d4ce9991cdaab88d162db7)
))) (.three (.three (.leaf 0xa6e4ba6)
 (.leaf 0xa6e4ba6)
 (.leaf 0xa6e4ba6)
) (.three (.leaf 0xa6e4ba6)
 (.leaf 0xa6e4ba6)
 (.leaf 0xa6e4ba6)
) (.three (.leaf 0xa6e4ba6)
 (.leaf 0xa6e4ba6)
 (.leaf 0xa6e4ba6)
)))
theorem ok17 : check c17 111 768=true := by decide +kernel

def c18 : Cover :=
(.three (.three (.leaf 0x14081347c64db30123910a685b916c)
 (.two (.leaf 0x500664cdad5c40679340bc42f71ec720aa8f15cd20c97b64abb614cbc49cd9edbadeb2edd0c62c66ab3b58ffb01469d1eb54a45a19e959068a8660d77c4eaa9698fe3ca4836441ac537baa52c01a57f4d3581dd173fb5c1ca8e261e88a045ae75abcfe76fa07c74b616ffb6ef7d)
 (.leaf 0x108d753122cc05a33b3777863e8d4b047d129fc3f6)
) (.two (.leaf 0x6b769df2029a6b6ed8a87f42e40f9abf0b07472f0ea07f76095c4f591dd3530e953eafa0a7431972b29d9c0b00fa5253ab812d571d4b)
 (.three (.leaf 0x9144c24e7b933584787ac99956f1f1f957f8f73c4f0397a4ed779ee709db213b27de09acf3ac59677d4ec87f71a9540bbf08493578b3c3)
 (.leaf 0x1334011e5ce0a24b1645c61)
 (.leaf 0xb4eebb24f977158dd1b2d5e0621631aa088b4343a7fcf27815db8b57f5986952c)
))) (.two (.three (.three (.two (.leaf 0x1ebd89001d8f145962f1906a706b1b41b49de732c4)
 (.three (.leaf 0x1ff8af4eff27a1ade147d1a4e2068acf9672f332c331507a5f2a790370afa4d99a13a0ca8a6411aadf858af0721d9)
 (.leaf 0x921a2be321bd7e57102ffdaaadce04f56f4987c0c82dc23e45e3560244a56243d0e8656730663bdb6492fc41fce56d6b96c26e34d0a2cfa8db81ae811694e2573e2f448c5aac9209437c11)
 (.leaf 0x12fe1312d1fb85dff353205e8961c5a4fffccc6ae0709f58f7e15e97b8971c8577d910f95cdd6e866d11e36d759acbc20621a6d7d7bdf4a1160c25bb34266e3af39280d6)
)) (.leaf 0x147a5574893b8ff7d4fc4f2f236aed0bc367e8c3aa13a32752c1ac48710f3559ec34f7)
 (.leaf 0x389fe03026a0383cd2514d836a0492a351e109a9f75c44169f5b40ad0)
) (.three (.two (.three (.leaf 0xc75771a6c59c186e50c47b4fc6213bbe)
 (.leaf 0x1bce2fc556dbc9a3ac99e410350b99db383de96c52531f71d127ce3869d90502ebfebbab033836c889c397253f3bf8581ee476ecebe7b0c9)
 (.leaf 0x262a549bf30dc7d5ad1557087ddb86c160da68b7c)
) (.leaf 0x5aaa488cb030d681a11a7a977a81053c39282c1985d38bd277805ca6c17f0fb3ed9d81686289)
) (.leaf 0x2158c30f3c80a85a25a813fdde93d8a244f75246cd24550817cbc39ae190477e39fb59f4d1ca2d8a59e6778caa1c283234ec)
 (.leaf 0x408e2f7e9e712fa7729bbb557ef5cbc4ff87c7)
) (.three (.leaf 0x138bf7ec491326b0cab4a0c87588d13137b2b16c771131245784b7b8d481dd8877d7494bb88ac920b8ae2a9ab591ea87141df53)
 (.leaf 0x938764e9d3246804cf5639abdfea7a9fd5bce)
 (.leaf 0x155cb7b7bdab6f7380a9df274acf183258f275489aeaad5311b2b51a03d824bd391a0e752da54)
)) (.three (.leaf 0x19d7c7decc71442d0e9bb8fd61bee2b611c1a0272abc43bdd31c9ede18e5b5b61)
 (.leaf 0x486e5d836f39f528eab2cf8fce007b3d3dc406f65609bfee152e26b6598c4a8cf715f0764544e95cdc5ae76660b8)
 (.leaf 0x486e5d836f39f528eab2cf8fce007b3d3dc406f65609bfee152e26b6598c4a8cf715f0764544e95cdc5ae76660b8)
)) (.three (.leaf 0xbbdfea7a15a424891c993dd2364c8803)
 (.leaf 0x20e903be6e8c237207d7359dc498ba3d092b0805c065379e53c629616c12)
 (.leaf 0xb410f12d7ac3ea4cc52278d05)
))
theorem ok18 : check c18 495 4608=true := by decide +kernel

def c19 : Cover :=
(.three (.three (.leaf 0x1f44d7fb3a60fa31548af884d839e70780bee442a4ea253aa2b9f)
 (.leaf 0x6ec0203ed353cf50b)
 (.leaf 0x144bfadd5b4e74604b45108484edfec265cb1d1c6ca165441e914a262001a276a86040)
) (.three (.leaf 0xa5961d2caa3e03a258616322dff8e83747dabd73547ba0b181a9a38182dc878e78988b937978d9de146e22c092d)
 (.leaf 0x138bf7419d9e258c9603d8b5f7007d7abf837a31faf7851e38b428d1569f5c0455b9ef6bbc7c1a3de924911934c87b3b4e39f74)
 (.leaf 0x5fc2d1b39f9d72f8f39e74859003b1d01bdb5f63e4ace46559fd80)
) (.three (.two (.three (.leaf 0x140729c3188239219fb1b177624ff6)
 (.leaf 0x57a799a80aa55511cc725a5c1236dc2f3e784b4f3b28fb4e124e17a92d5d1413c45039fa6c628002)
 (.leaf 0x4c3babb4523f6b0f8f7983672e332a5a962cc61ca5f3570d6344a7b05010a2817f8b21c72d641d04196e524cde438e0f8f6)
) (.leaf 0x3de221685bd3053435a89198396ac0e)
) (.leaf 0x360f32d59270c3467935b59e1494c379a2f5b264510b10eaaab70a4067158b9cc9ac66d32b6a8a2ada6dfa740e)
 (.two (.three (.two (.leaf 0x1c963ce113e2d922234f8ebf74cc02c01a53c0c31d56255d253dd17ec56141b9bf6a20085fb097b50f043e714c3c6d27abf94e8c956bea49ea7b048de5edb923d39c1357bf71469761bd0c8eb8afe82c136afb7e5c52701c4787ac59dba2a320)
 (.leaf 0x27dd366688116398014bdadcac9022e960e17a9fb2cf9688)
) (.leaf 0x3efe28e04ec9983b6bc5cb727e264ecb30b5b0af364da47fa05376f088fe447f9eb25c5387450c25fe9e0bbea4ca42f0e236b69c3c05a90)
 (.leaf 0x3acda7155884637532ac4bc0)
) (.leaf 0xb4eeba4340afa12d50511d83d3fa57d1f9aee47812449b737b8caa9c51fe0f0bf)
)))
theorem ok19 : check c19 2031 4608=true := by decide +kernel

def c20 : Cover :=
(.three (.three (.leaf 0x1100b88600a4f43a93704b4869b3f4e2852fede467a8eeffb3698e4ac1c394156a9bfaded4ec1439b04758c4b141656663b140d14b22bd8a84a80e3ccd)
 (.leaf 0x18d006d5a9e14a7d7a2c37ef6492c121191d613eda8732c5f26df254c93599a686adc9b42f7c89324b1543423259ea7f6ea097561dd8d7b4b49f55d89d53482)
 (.two (.three (.leaf 0xad697b4b6eb48f69308e31e7ef7a4ebdd126453bf19fbf5a2e4a43426d)
 (.leaf 0x24465db60569adcb5ab639b8d8a11262c2)
 (.leaf 0x7eeef2cdd5866c5c9b08ccae291813a1afb0cbfddd8ab03d9abf821ded8081eed233904d96dd66fb11d7c8a91f41914ae7796f7a917cf7aaaa7ab0539f7fdffe4e91d2a78d5fa3d424aa282)
) (.three (.two (.leaf 0x417e57483815b9b13654f335d159b0744fa89996635c45f7815d04384e6fe7ec3db11255fb3313)
 (.three (.leaf 0x586bdfc340fedb4c7fad8d6f4c7d69ffb07924ea892d67e46ca07d26400332a604d1096f20754902)
 (.leaf 0x7af63f9e04f7a024bfc732604baafc15c54e8d6ac7)
 (.leaf 0x57015dd93cb2c534562dd4)
)) (.leaf 0xeeaa634a780709b33718dc560bdbd46c3a903d3bede374dd98aa1ce1444bf4640b5ba01b53462a1eadf79afd2638bf56047ec4bccb50936752344215dcb60d094a97334c335d)
 (.leaf 0x6af85dbe6bcc156e8f48c33cc10ec274259d57daeadfb33a0a56430d8663d97fd368)
))) (.two (.three (.three (.two (.three (.leaf 0x3bdf6fc8c094d701c430e3791c1cd4057f6a194b8f183b38e7ca71424e78cee51608fdf8ed6e9df865b7a45d507035e39b94cd24)
 (.leaf 0x6a0f309385518a8691a556b2e4fd9156082b0c3d26ec9ea04a878ebc3f1900e48c38)
 (.leaf 0x17a6a65ad990472893337636e015395fc1fd59e3d2145758ca336a4a8fc791828caeb23c765c4eb37862c3f23c5)
) (.leaf 0x1c222d879930a07f07d03e9a2936f1a44bad01c3a4509c253a7a15fe423cdebdb1be)
) (.leaf 0x486e5d1dffb78c028bcb6af8a389a3e2265d857e57b3af91e8e92d1f15d891e5fbf7f1a71f6f2d18baa47c22afd9)
 (.leaf 0xbd7cf7a15dcb52b59ed99dbd9ead502a)
) (.three (.leaf 0x43e2143147c1b228154fd6cc9c82d2d2b09db62b12a89b60ef297358244e9b2fbab1fcee3493a1)
 (.leaf 0xa4d29f1328c91c0334f5e234f3ac1be2dda8d49ef61572bad89)
 (.leaf 0x2131669fbbce6b74183804dd11ae635e7f7fdcbb498df64f7db7007c3aa4)
) (.three (.leaf 0x64c9b388f4995249e5944d183008ac81159a99c4d2eb626a2f20268e97ce5)
 (.two (.leaf 0x337025961773f09beddaeedb9d94853387f75cb917a66d2f5b4dc96ad11220831c1859ac719fab8d324)
 (.three (.leaf 0x26ae7bbdc50027c88fa87f7654539f2677d9fe9102c2b0e96cd07c1f84f83a81bdc8775905cd41cd0)
 (.leaf 0xb4eebb253f2171621a7a5721315992536edaaadf5d0522dc09ee30ecef8d87c32)
 (.leaf 0xa7022aa56d6b01b9cf278f5932f4cb93140238cd418e78dc8f1a2c202decbf5500289d6fe1d296e9a79681274d8)
)) (.leaf 0x6f1310e53f52c3573c769349ec7c5e16562)
)) (.three (.leaf 0x222c4d72444d701e00eeee8ea85)
 (.leaf 0x222c4d72444d701e00eeee8ea85)
 (.leaf 0x222c4d72444d701e00eeee8ea85)
)) (.three (.leaf 0x3ddb1d9b2c05be8ba9f4c94e)
 (.leaf 0xa7011ae3108195cea8643024b04c88e7d41406783f18dce23f4ff3283ed799747662fdda60ac87ac27291650d71)
 (.leaf 0x14081825c133328b96659f5689523b)
))
theorem ok20 : check c20 3567 4608=true := by decide +kernel

def c21 : Cover :=
(.three (.three (.three (.leaf 0x10eca5bfdfc130425dbfc6dd1d43bfd23ab6f7a1095db2def037b5d8402dd6378c292cfa602ff2c0c2)
 (.two (.three (.leaf 0x83cb99862233f5a681640368206e647d90118c2ba59265d88b465a23431910f9fa9ee1509f71e3d92ecb4c38460e76d6fa76c2cb09bcf1bff345c7d083c7624618be03e0)
 (.leaf 0x43e2143147c208c85e1ef4326f09ed178423730aa9662943efe9fbdfb93e54b4ed35b649604933)
 (.leaf 0xa4d29f1328c91c0334f5e234f3ac1863144056ba7aa681a4b85)
) (.leaf 0x57460bd35e8ec0db17320a3453ed3d2e368c2ecca5ca8041f0c58d0493be4f)
) (.two (.leaf 0x57460bd35e8ec0db17320a3453ed3d2e368c2ecca5ca8041f0c58d0493be4f)
 (.three (.leaf 0x3a6cd0b5582e80daf5630fc306e0e0d23d2c615053a8efb621ef4be57f9c9de3824329692b11809a8236db79e49284ee4e5bfe047f726379dfd7cc59e02561a36171abef68e1b3c0674ac46d0566ebb84577bc876db78e1ef)
 (.leaf 0x486e5d1dffb78c028bcb6af8a389a412679801dc931271e6cbc461deb38d1f5732e26f288aa50ecfaa37c169cb01)
 (.leaf 0xafbd2afd663d0503aaf9ed6fca2adc0caa874b5e1c01b4aa6929e5b0e099fa28932c887b65076793fd1cd3c6cef77d87c2)
))) (.leaf 0x1045dff1df8949bc3562908086bae93)
 (.three (.two (.leaf 0x57460bd35e8ec0db17320a3453ed3d2e368c2ecca5ca8041f0c58d0493be4f)
 (.three (.leaf 0x8be12bf6f4a8df2aed15790440685c08137d68d93167973bf293f43faa3318faea813beea3aa38ac02ec87de7fb0e8debb73d1fa0d40d4f5d95422fe9e0efa2b798dc416059b5e6)
 (.leaf 0x23916ddd1f0249b9de21c3c4b2c5c4d783198b4fc19734a0527e08ca15ff28ff367d336370277ac862a27b44fa74cb3f308ba11f807f88f5dac870bf47b0f72efe64c067f71224e2db6)
 (.leaf 0xa305607e5ef0ea6be6850a4da0a81951021d8539c2cceb0fb2fe4545e4a137c279bba62dd2bc1b2097da5aacf46f8b4ce8b7695cbdcceb2341f33fb77a5bc7b22123ca61fd20d3b39c7b078db3fb40d25385)
)) (.leaf 0x1100b88600a4f43a93704b4869b3f4e482e3537f0d9604cc1862eded5f6011b731ace5d596339c65ad77cc0d63527f493b66bc80fd3b79cbabf9d58499)
 (.leaf 0x1fb048e3bdb7b293bfb37018ca80b73096cf804280ffca94b402c010c264b2faad0bbabf3a5b7f32c9d197b6ebca0)
)) (.three (.three (.leaf 0x20e903be6e8c237207d7359dc498baf9def68d303e09597ccbdd186b0ec2)
 (.leaf 0xb410f12d7ac3ea4cc59b6c19b)
 (.leaf 0xbbdfea7a15a424891c993dd23ddbbc99)
) (.three (.two (.leaf 0x57460bd35e8ec0db17320a3453ed3d2e368c2ecca5ca8041f0c58d0493be4f)
 (.three (.leaf 0xb4eebb24f977158dd1b2d5e0621631aa627e6b8fbc7d515e2c51399e262e6b266)
 (.leaf 0x8a0c603b2cdb42f65fdafe154916c4c835ca703c65e67422e5a3f810f5bb42277c4f5e74a615c79e9f710406dc7da46874bba9b)
 (.leaf 0x1334011e5ce0a26134f28e7)
)) (.leaf 0x14081347c64db30123910a6feac602)
 (.two (.leaf 0x57460bd35e8ec0db17320a3453ed3d2e368c2ecca5ca8041f0c58d0493be4f)
 (.three (.leaf 0x599b897395fbfba63de0c78ff248e65b98315e92cae557e30195ae903aaff4843e29ece253d446ab655cb43a5ae0646100ae97ba0628b87f43c8f946)
 (.leaf 0x3787a400592d47683dc36f2066fd3073304a242dcc13aa13dbd3d9f0b1248ca00c5db9112dc01bba3d654f30769d72605aee1b4286ca21879505e143dfa36de06f95eec21a310e865984b39acd9fb41caa79716c1d)
 (.leaf 0x21ccabcc04382f900dc1aa6fbe8f4c3cec72068c9474a8781b074de8b3a26355997f7ffa2af74f49008e81cb47d95968869ddeddc0d93cc4b210809f2396e0a691602386c66f)
))) (.two (.three (.three (.leaf 0x408e2f7e9e712fa7729bbb557ef5cd26ea544d)
 (.leaf 0x648356d5dd4fb62e2298fab424d758e467d3a98eb47a2e9c834688e91ef5b8c4adb7355ab960f084284e043313234ac60217f184fcf8f7689711445d31bc025466a79e32c6dfc5d4188df7031da517437cb6093)
 (.leaf 0x34101eb0fd175f152a315e826668c47aae0157074709e0b36f87045e3a23d45331d601c05322258edc5c48166a14a0111ad7b870d8199768d804b33ea24)
) (.three (.leaf 0x155cb7b7bdab6f7380a9df274acf18324a97cd29c675d17875cd49be8fe634fc452ae5b873c7a)
 (.leaf 0x4913c8e9ee4459787e5f4a539ebb2ffd8ea723c27e7f0f49eb722f7a6bffe0ab50b423a85ae5e8ec58b7412acbed)
 (.leaf 0x938764e9d3246804cf5639abdfea90be82854)
) (.three (.two (.three (.leaf 0x1ff8af4eff27a1ade147d1a4e2068b79789504385f9af91ff54fd032c36c32cd30d76a1643f3ff14506ff10aa2fcb)
 (.leaf 0xb095c9d63e914560e8e19db56d3a2ce66bb611b089a92eb98acf7609691c597c55f8eb0f81b3078aa9ab62094a5ac31214e0ce8b84aea21a7635554e44752aef1c15ddaa5d)
 (.leaf 0x96d7a47acd007bb01e1b79463f255829974c8003d6c69778f83b36992de5e8e3a977492a509e0)
) (.leaf 0x2e405f547a59e94d6d536291a7a574422acd1d53e10cbf650d58edba03ee8dc917013e61890d500bd576390cb2ceb82d8e)
) (.leaf 0x567a7be2aa8c2926de09b1271637ef02544dae16)
 (.leaf 0x389fe03026a0383cd2514d97a866cb7c78fd1ddefd2c81fd37be5b6c0)
)) (.three (.leaf 0x9f77c2a0e0e04c7be79fe6382d5d67377e06028171b0d9b3d6b9cdb590198a424abbe9874e4ef103e4df0d61aa67f6ec2ba372c1bfc8a5e3fb35c3c91197)
 (.leaf 0x57460bd35e8ec0db17320a3453ed3d2e368c2ecca5ca8041f0c58d0493be4f)
 (.leaf 0x57460bd35e8ec0db17320a3453ed3d2e368c2ecca5ca8041f0c58d0493be4f)
))) (.three (.three (.leaf 0x360f32d59270c3467935b59e16c1b3c4f99da91135104d2b653ae71fbaa964046f4acd1280a4ba757c890dd3f4)
 (.two (.three (.leaf 0x1bcdadea2297c302c4fa5a53c17210300b6d91a0dc085471e24ff73e8de31501dcd1c7d38706fdc2f007599e95c94d5139587b62c83e896f)
 (.two (.leaf 0x1db72c4485e4487529aad147dbdecf9f5434f1c126d337)
 (.leaf 0x1db72c4485e448747f0ca940a4934dbb32caf0d34e20dd)
) (.leaf 0x246fb1211ed220d6070e353c24c524634ac6cc713a53d76aa2a9f50ed188c6db9c3a3f55ff)
) (.leaf 0x57460bd35e8ec0db17320a3453ed3d2e368c2ecca5ca8041f0c58d0493be4f)
) (.two (.leaf 0x57460bd35e8ec0db17320a3453ed3d2e368c2ecca5ca8041f0c58d0493be4f)
 (.three (.leaf 0x140729c3188239219fb1b2d94d1c7c)
 (.leaf 0x10c714692a09a5486818944d7ddc0da7f681c89e46df24c69fb34591d022abc9afcbea4df876b50657)
 (.leaf 0xb683cc43c36714a93e6ab35cdd2e7bbecb09576015a4e293eac7dbebe5046ccb4)
))) (.leaf 0x1349b9bb68ee110159b06f3f1d87520d839b85c6cb079d5a45d08e653c9edc1)
 (.three (.leaf 0x5fc2d1b39f9d72f8f39e748593de430712466d3056ee0976dc0550)
 (.leaf 0xa5961d2caa3e03a258616322dff8e4812afdaaf3a8a0eb2ffc45fbc36cb041e8159977a5fc3204dfff40001e073)
 (.leaf 0x661f2b229049e8bf24a661c11f5b7092384e6c9f1842a5c28fd9f0e33e604bbcc35df3a207e0828df3a3a6d420c7dac9c9939)
)))
theorem ok21 : check c21 1263 1536=true := by decide +kernel

def c22 : Cover :=
(.two (.three (.two (.three (.three (.leaf 0x6ec0203ebd3a853b5)
 (.leaf 0x332e820a1db02bf833f6f21fcad640ebd2414d22860424c8a407cbdeff46839c135654c82857b343a634e916e443ca325bafcb4ca8d8b335)
 (.leaf 0x1f44d7fb3a60fa315479a3678f27c29f4c8c0413d81749c0a4df5)
) (.leaf 0x10b65eb4ef92578010f7d1ac57216390ebd6a1060c696fed7d6707190ca6bca833bd13aeb24885b338b6bc5989889e8e8c34a0ce7ce4593)
 (.three (.leaf 0x360f32d59270c3467935b59db0ffa561889bb2b4e57ae3dbd72cca0b4cb356210c7526ec401998d281b2e388d2)
 (.leaf 0x8f49027c0845c46d735a5e8010718160566298343499004a2ba45fb42f9f1a2)
 (.leaf 0x1434f0c9428e0c25f22c96742b5acf)
)) (.three (.leaf 0x4b513bc24b3b85d822d3fd7764f77db2f7eda602859d1e902eab366ffb2)
 (.leaf 0x29f48caf9dee9990123b3d15d4943c6c5a69b6c9c57095e2d58205b)
 (.leaf 0x29f48caf9dee9990123b3d15d4943c6c5a69b6c9c57095e2d58205b)
)) (.two (.three (.leaf 0x7212b325df33c660df0abc2304bee622759224fbc6f83e691c90e636ad3e3ae3f2414d9deb6ab25cb5db0cf5d9e99b422741b2d39bbc45fde48)
 (.three (.leaf 0x14081347c64db3012391090e5624ac)
 (.two (.three (.leaf 0x93bd532f183420eaf35dffc5b1f70449b77b7)
 (.leaf 0x17bff506b5eb6b21ba925d8b12c9cb2841d1a6421aeba7115ed45b2f74f9b1885273b77da)
 (.leaf 0x2f064e2a125df0d888a43a8a977d8d5a3fa6a51be4090b6d00ea2f6d30ab5f6db39a0e9b5415ee25aa2dcf187b72b0da18898b4bd442c)
) (.leaf 0x1a14975300594bc5479891e4c927f437a2b91a20358424d97451280971ae74777e86075944fd9ff00b6acbc)
) (.two (.leaf 0xa2aefd043aab1e6c76714e3c86437e9e4)
 (.leaf 0x24c59e5d41d16fefd7e1582b746c02e1cb7e5be0992f4cd2841f11ca696dedc998d)
)) (.leaf 0xb9c98486f99cb21f81972316623e421cf4595787445bfac9ec79ea45b02be64165ce3ebb77ca91f8b6eef984632add313ca01bca62e2da6cd73e200796047f8521f1b5d71a31e2c0d)
) (.three (.two (.three (.leaf 0xfc0982b0102306b6032bcad54d3e419308)
 (.three (.leaf 0x389fe03026a0383cd25149a46fa7cb4ffc23802b53a6c6a903e2ee8fa)
 (.leaf 0x486e4e56cb5da34913675e037648eb4edab37dc42291135bd6787fa764f2fd9fc7829847800db2f7df7f4c40526b)
 (.two (.leaf 0x33ced145f83d4c3d9f258cef3ab11a383603eebb08102abf0e91ef82345f143aacdfe0b23901)
 (.leaf 0x1d9ada6a25377808b25bd863a65838238a3c0075c24e0bd99f099653a538ecb84d78a1ae673)
)) (.leaf 0xf7c728331b80d6cb9f2eee7e33455b83e38c2ce5721720691ecd82463aea78b1fa62093e3e860f65e5c0b2a9ab964fb61bac773d413)
) (.three (.leaf 0x5a9927e)
 (.leaf 0x5a9927e)
 (.leaf 0x5a9927e)
)) (.three (.leaf 0x2ec9790126ecf80fd183101b027e8b7b246d5340ba48af6c1c23232e6a22bd)
 (.leaf 0xb410f12d7ac3ea4caf092ebaf)
 (.leaf 0x8829dd0cd37a9c2cf86896112f9b0c9f8b00537b9c1ca75d6ae496e7)
) (.three (.two (.leaf 0x902a6d45ec74eb26f277c5611dbc8ed220fdb76c5a36b13475c5900e683352202b3108a20dc43e34a58e3de44bb3e460dda9dda39dce7c)
 (.leaf 0x5a9927e)
) (.leaf 0x14081347c64db30123910906c6f016)
 (.leaf 0x195ed1ddf507995dbee99d92058bd5a98448c8859d66f76aa34ba8d9c42c0480e8060cfd4cf158360f5d126d1876d263b2695ee7247ac8617089486a)
))) (.three (.two (.three (.leaf 0xe5277881302cc642b224376631005f4c6c14108be2d251eabb06ac0cd65fe343dd2febb37eae3cfed822edeece31c652bdb91437eb36f7ef5c5dfe70cce9da63a41f29d73aa00b43a51b52c4ed2)
 (.leaf 0xedf24e562d0a342b5f8a114e865f64002d1570fc4fa196dc769944f51ea7c3b5fb13a1068742153376fb9907a7fe36ddc0d1a49876b2e96d2fad9906e9)
 (.leaf 0x26e98177446ca57a5bea9a6bafddedc65216401015eca9e3e350a33722daf6e73625a77411150208fad3b05a4306a6f18fef0068bdc397a1d4ee97d55)
) (.leaf 0x2369c703f19c6f36050cf4d3d6bf3e3c404486979ab5ff7ca86e4bc40940dee32f3cc1ad8cf03b29fbee144e837cb47a0f04)
) (.two (.leaf 0x7b0d07da42113e5581115d4062059872af14277df5)
 (.three (.leaf 0x1748d5948c896d3694b5dfb0f00c477846d8840c2e4a9fa6bdfae9f3085977833cf795fc9b9d17455ec72ae5f0bd0cbcc3320dd78b5beadefcaf36367a12df14bef32eedca9418d0fe44aa1a5816a321e878)
 (.leaf 0x4cde057e0e9475d0904b3b28f6075c89f24f099fd42287b91afd25a02e96beb176d08b43e1d58b9667dbf2b48cb0)
 (.leaf 0x3ddb1d9b2c05be8a486027f8)
)) (.leaf 0x1b10023c316ef6f37ad386bc6)
)) (.three (.leaf 0x1d9577)
 (.leaf 0x1d9577)
 (.leaf 0x1d9577)
))
theorem ok22 : check c22 303 384=true := by decide +kernel

def c23 : Cover :=
(.three (.leaf 0x8b333efc563c)
 (.two (.two (.three (.leaf 0x420326dc7a92690dc32d5d18a1e72cfd7f14944d2f95a25057378d3da8c098f9981a15e)
 (.leaf 0x1ad1eb4b5eac50039e872e1b069eee71ddca35805a7466c0393af2d12976e7672)
 (.three (.leaf 0x196c6592dcec8fd48b9012b757826f26444304699c635171606d9d)
 (.leaf 0x8bc502c72bae1253c25973e6d0a0ec6858802b93c5cbd4bb25b6920bcfd)
 (.leaf 0x178d7e816c3cc090f258fc9718a1a1e6f395d3c67850)
)) (.three (.two (.three (.leaf 0x5a9927e)
 (.leaf 0x5a9927e)
 (.leaf 0x5a9927e)
) (.three (.leaf 0x2444b9252690f14b9a22e5368aa92b0a4a)
 (.three (.leaf 0x5c568f8d0660d1589ff73702a22ab9a024639dd37c37a01988d62e7fc103e11d7c28c176965122c791fac93)
 (.leaf 0x9bd4a14a4ed20a5b8fbbdc5a82a87bfce4f1a8004c315627f2fe4cc871b8c12064670c85fa6965cd6ac5e5c84b5f799a266f745de4ec21978209f80a4b117fb017c63fceffcc3a7a5e6519c0357762bf5001400f30a4ddc819730a54f9da89facc8e4)
 (.leaf 0x600099ce3a0a6a1d78dd1ea08d21f168bb1f343f574a64a47174568086e0ad496c80f4d6ab9ba9a9509a7cd7c166c7e694b7bf028093aefca0d88e49418bfe51cbe3ce98f352d00f40065e9d08fc106268b492523391cb484a26507976116fa7df9ada54a081064)
) (.leaf 0x50520615e24ca2cdc4745489598e4ee0c1dbd6eaa73c9c662ff9514ca5ae74136c566f301890c7f26da8f032d8c1c75417f4af815b)
)) (.three (.leaf 0x986b8ef16df6834d8c86722d8c2096e82e06f18e0d84fdcad47d780b88d46c91bffee027866dc51f249027b409ce7b3c8c5)
 (.leaf 0xf4702ee329c336a5eaa8f7d5188e4de100b6c11500d730abe3a7cb39e746)
 (.two (.three (.leaf 0x45dab5653cccfb8177d1e251dbb1252fc6ebd509571dbd346f25320ebdaf299a7a396a5b3dbf37e7f8353b821f15bd0f2a027b4599a527cd55d46b91dc4f9)
 (.two (.leaf 0x111fc275e50fcec89b556ccd162a9e3ac203f8)
 (.leaf 0x2d0ee51807f15847746f5cfc2047cf9dc4706afc5a8bdf1b175d8c0e3d5eb235674fcf8f77f868defa514d13c09b922)
) (.two (.leaf 0x2d0ee51807f15847746f5cfc2047cf9dc4706afc5a8bdf1b175d8c0e3d5eb235674fcf8f77f868defa514d13c09b922)
 (.leaf 0x111fc275e50fcec89b556ccd162a9e3ac203f8)
)) (.leaf 0x5a9927e)
)) (.three (.leaf 0x6e917b6a1e21c4de7)
 (.leaf 0x1ab31fba2fdc8342379cc30827d7adff0208e8e1f4a38b921a0f2605821df4127b54c0a3cfd36fbb7a6ac4b118e20d29550115ddef4f434796785d8d4a64cbf)
 (.leaf 0xa11d5d9d86a8ff84e4c4e1e67bce25f62b8015cbb81b)
))) (.leaf 0x1d9577)
) (.two (.leaf 0x1d9577)
 (.two (.three (.leaf 0x25b822f22e391098f957bdc0da772dd808436f439185929ea3d5db85f229536625df12)
 (.three (.leaf 0x610bcae4a554cda1438cd3ad59267a567d8fdd1141463fb171d8497b2b87dc10ef86a16c4bbdf0d6e1375368ffe3bb)
 (.leaf 0xe6a8fce6745708de10aac25600bed161083ca787fa4225e599b19b039e0a)
 (.two (.leaf 0x147bbfe66d6ffe088292e79f50addbd247eccce79400990b1dddff58e1e5ae9ac0eb24b5117e8a7972d5cfc9ab48)
 (.leaf 0x1e8e441f2dda8e75dda3140780ba8bd6e7a3437e999e1566b9b98f9de7d18f45b8f1e97fd46f81b3f25277df0672201eca2c5bf390230f3832976916097223)
)) (.leaf 0x106ff44be5d12301c1532027d9fb8ed44507f02429834a26e9be9fad8501c4b5c3aa19b4ae30eb4023c28c1d337e9958fa8297a7fc3dd0c3f45abebc56b5733e0605022e6)
) (.three (.three (.leaf 0x10783bcd43f058354d0ce3d11a4d11f9efb3b32e13479160c0681e96ca9358b223a1fea1a51c35c47b2a26aac429a076ddd51af36714123e48345309af627d9e1fc914426)
 (.leaf 0xcb0ac62b06ca78a93fc0fa31130170aded8742c3d3cabe9521b579217d9adf29dc36f2413c328869244c57e3e4e129432df08c1bc13dd5cd74444b5)
 (.leaf 0x93bd53e719fa86b121f9ca2710868f68dc16d)
) (.three (.leaf 0x9583069923164cd86e0e778300292d6b72d1073bb585e70e55fcaeee55582a4b4f3b1ada7b022)
 (.leaf 0x28e391581f3dd9c675bef605d46ae4eb77c9e79e508ee2944c86a374a6885e3785e79dd234937ee9f94d04b19e3dc7e41cbbf5cf469317cd08804a0e58f499b4)
 (.leaf 0x4f2546b191ab11b6010caf544c80d8d15bb89b1bbfd221e75cd46e411d4aff7d1a)
) (.three (.two (.leaf 0xad71506a4f9ac24a7af79307f062bcdcd450ba2f5cfa3ed577897dd00b)
 (.leaf 0x5a9927e)
) (.leaf 0x610bcae4a554cda1438cd3ad593ae1d030279a61ccccd4cb8ced983361f42db1d2b856c372fc62798a364d3f20f195)
 (.two (.leaf 0x6f127701c44b170f8462c75b83266de0a85)
 (.leaf 0x5a9927e)
))))))
theorem ok23 : check c23 175 384=true := by decide +kernel


end CollatzConjecture.B09BottomDescent
