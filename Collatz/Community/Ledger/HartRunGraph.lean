import Collatz.Community.Ledger.CenteredTiles

/-!
# Transfer for a graph of five possible odd-run lengths

Source: Matthew Hart, Principia n-6a88bfdf64, with the four-short
subgraph from n-184966ca73. A row digit j expands to j+2 odd
shortcuts followed by one even shortcut. false = L and true = J.
Row inputs are whole words with actual parities by CenteredTiles.parity.
Generated from hart11.json using graph_lean.py. The proof uses
only explicit affine witnesses, natural numbers, and kernel checks.
-/
namespace CollatzConjecture.HartRunGraph
open CenteredTiles Function
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.style.longLine false

abbrev Node := Bool × ℕ

inductive Step : Node → Node → Prop
  | r0 {x z : ℕ} (h : Applies [true, true, false] x z) : Step (false, x) (false, z) -- 0
  | r1 {x z : ℕ} (h : Applies [true, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false] x z) : Step (false, x) (false, z) -- 10000
  | r2 {x z : ℕ} (h : Applies [true, true, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false] x z) : Step (false, x) (false, z) -- 20000
  | r3 {x z : ℕ} (h : Applies [true, true, true, false, true, true, false, true, true, false, true, true, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false] x z) : Step (false, x) (false, z) -- 10020000
  | r4 {x z : ℕ} (h : Applies [true, true, true, true, false, true, true, false, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false] x z) : Step (false, x) (true, z) -- 200111
  | r5 {x z : ℕ} (h : Applies [true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false] x z) : Step (false, x) (true, z) -- 500111
  | r6 {x z : ℕ} (h : Applies [true, true, true, false, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false] x z) : Step (false, x) (true, z) -- 1300111
  | r7 {x z : ℕ} (h : Applies [true, true, true, false] x z) : Step (true, x) (true, z) -- 1
  | r8 {x z : ℕ} (h : Applies [true, true, false, true, true, true, true, false, true, true, false, true, true, true, true, false, true, true, false, true, true, false, true, true, true, false, true, true, true, false, true, true, true, false] x z) : Step (true, x) (true, z) -- 020200111
  | r9 {x z : ℕ} (h : Applies [true, true, false, true, true, true, true, false, true, true, false, true, true, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false] x z) : Step (true, x) (false, z) -- 02020000
  | r10 {x z : ℕ} (h : Applies [true, true, false, true, true, true, true, false, true, true, false, true, true, false, true, true, false, true, true, true, false, true, true, false, true, true, false, true, true, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false] x z) : Step (true, x) (false, z) -- 0200010020000

def Pattern (m : ℕ) := ∃ x : ℕ → Node, x 0 = (false,m) ∧ ∀ i, Step (x i) (x (i+1))

def den (s : Bool) : ℕ := if s then 6561 else 59049
def add (s : Bool) : ℕ := if s then 46287 else 295245
def num (s : Bool) (z : ℕ) : ℕ := if s then 28871 * ((z+5)/4) else 28871 * (z+5)
def Link (v : Node) (y : ℕ) : Prop := den v.1 * y + add v.1 = num v.1 v.2
def Entry (m : ℕ) (v : Node) : Prop :=
  ∃ a k y, 0 < a ∧ a < m ∧ shortcutStep^[k] a = y ∧ Link v y

private theorem init {x z : ℕ} {w : List Bool}
    (h : Applies (true :: true :: w) x z) : 4 ∣ x+1 := by
  have p := (parity _ _ _).mp h
  simp only [Follows, ite_true] at p
  have e := p.2.1
  rw [shortcutStep, ite_eq_right (show ¬Even x by rw [Nat.even_iff]; omega)] at e
  omega

theorem start {u v} (h : Step u v) : 4 ∣ u.2+1 := by
  cases h <;> rename_i x z hw <;> exact init hw

theorem growth (u v : Node) (h : Step u v) : u.2 < v.2 := by
  cases h with
  | @r0 x z hw =>
    change 9*x+5=8*z at hw
    change x < z
    linarith only [hw, Nat.zero_le x]
  | @r1 x z hw =>
    change 177147*x+321859=65536*z at hw
    change x < z
    linarith only [hw, Nat.zero_le x]
  | @r2 x z hw =>
    change 531441*x+820865=131072*z at hw
    change x < z
    linarith only [hw, Nat.zero_le x]
  | @r3 x z hw =>
    change 1162261467*x+2381213219=134217728*z at hw
    change x < z
    linarith only [hw, Nat.zero_le x]
  | @r4 x z hw =>
    change 129140163*x+212307059=8388608*z at hw
    change x < z
    linarith only [hw, Nat.zero_le x]
  | @r5 x z hw =>
    change 3486784401*x+4152119569=67108864*z at hw
    change x < z
    linarith only [hw, Nat.zero_le x]
  | @r6 x z hw =>
    change 10460353203*x+16221057787=268435456*z at hw
    change x < z
    linarith only [hw, Nat.zero_le x]
  | @r7 x z hw =>
    change 27*x+19=16*z at hw
    change x < z
    linarith only [hw, Nat.zero_le x]
  | @r8 x z hw =>
    change 847288609443*x+1675196122447=17179869184*z at hw
    change x < z
    linarith only [hw, Nat.zero_le x]
  | @r9 x z hw =>
    change 3486784401*x+6785622325=268435456*z at hw
    change x < z
    linarith only [hw, Nat.zero_le x]
  | @r10 x z hw =>
    change 617673396283947*x+1418682087849463=17592186044416*z at hw
    change x < z
    linarith only [hw, Nat.zero_le x]

private theorem finish (w : List Bool) (s : Bool) (z y : ℕ)
    (e : den s * (coeff w*y + offset w) + 2^w.length * add s = 2^w.length * num s z) :
    ∃ r k, shortcutStep^[k] y = r ∧ Link (s,z) r := by
  have co : Nat.Coprime (2^w.length) (den s) :=
    (show Nat.Coprime 2 (den s) by cases s <;> decide).pow_left _
  have hd : 2^w.length ∣ coeff w*y + offset w := by
    apply co.dvd_of_dvd_mul_left
    refine ⟨num s z - add s, ?_⟩
    rw [Nat.mul_sub]
    omega
  obtain ⟨r,hr⟩ := hd
  refine ⟨r,w.length,realizes (w:=w) hr,?_⟩
  change den s * r + add s = num s z
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^w.length by positivity)
  rw [hr] at e
  nlinarith only [e]

private theorem div4 {z : ℕ} (h : 4 ∣ z+1) : 4*((z+5)/4)=z+5 := by omega

theorem advance {u v w : Node} {y : ℕ} (h : Step u v) (hn : Step v w) (l : Link u y) :
    ∃ r k, shortcutStep^[k] y = r ∧ Link v r := by
  have hu := start h
  have hv := start hn
  cases h with
  | @r0 x z hw =>
    change 4 ∣ x+1 at hu
    change 4 ∣ z+1 at hv
    change 9*x+5=8*z at hw
    change 59049*y+295245=28871*(x+5) at l
    apply finish [true, true, false] false z y
    change 59049*(9*y+5)+8*295245 = 8*(28871*(z+5))
    linarith only [hw, l, div4 hu, div4 hv]
  | @r1 x z hw =>
    change 4 ∣ x+1 at hu
    change 4 ∣ z+1 at hv
    change 177147*x+321859=65536*z at hw
    change 59049*y+295245=28871*(x+5) at l
    apply finish [true, true, true, true, false, false, false, true, true, true, true, true, false, true, false, true] false z y
    change 59049*(177147*y+442571)+65536*295245 = 65536*(28871*(z+5))
    linarith only [hw, l, div4 hu, div4 hv]
  | @r2 x z hw =>
    change 4 ∣ x+1 at hu
    change 4 ∣ z+1 at hv
    change 531441*x+820865=131072*z at hw
    change 59049*y+295245=28871*(x+5) at l
    apply finish [true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, true] false z y
    change 59049*(531441*y+1424425)+131072*295245 = 131072*(28871*(z+5))
    linarith only [hw, l, div4 hu, div4 hv]
  | @r3 x z hw =>
    change 4 ∣ x+1 at hu
    change 4 ∣ z+1 at hv
    change 1162261467*x+2381213219=134217728*z at hw
    change 59049*y+295245=28871*(x+5) at l
    apply finish [true, true, true, true, false, false, false, true, true, true, true, true, true, false, false, true, true, true, false, true, false, true, true, false, true, true, true] false z y
    change 59049*(1162261467*y+3791250091)+134217728*295245 = 134217728*(28871*(z+5))
    linarith only [hw, l, div4 hu, div4 hv]
  | @r4 x z hw =>
    change 4 ∣ x+1 at hu
    change 4 ∣ z+1 at hv
    change 129140163*x+212307059=8388608*z at hw
    change 59049*y+295245=28871*(x+5) at l
    apply finish [true, true, true, false, true, false, true, true, false, true, false, true, true, true, false, false, true, true, true, true, true, true, true, true, true] true z y
    change 6561*(1162261467*y+3852046915)+33554432*46287 = 33554432*(28871*((z+5)/4))
    linarith only [hw, l, div4 hu, div4 hv]
  | @r5 x z hw =>
    change 4 ∣ x+1 at hu
    change 4 ∣ z+1 at hv
    change 3486784401*x+4152119569=67108864*z at hw
    change 59049*y+295245=28871*(x+5) at l
    apply finish [true, true, true, false, false, true, true, true, false, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true] true z y
    change 6561*(31381059609*y+98042854817)+268435456*46287 = 268435456*(28871*((z+5)/4))
    linarith only [hw, l, div4 hu, div4 hv]
  | @r6 x z hw =>
    change 4 ∣ x+1 at hu
    change 4 ∣ z+1 at hv
    change 10460353203*x+16221057787=268435456*z at hw
    change 59049*y+295245=28871*(x+5) at l
    apply finish [true, true, true, true, false, false, true, true, false, false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true] true z y
    change 6561*(94143178827*y+310277483099)+1073741824*46287 = 1073741824*(28871*((z+5)/4))
    linarith only [hw, l, div4 hu, div4 hv]
  | @r7 x z hw =>
    change 4 ∣ x+1 at hu
    change 4 ∣ z+1 at hv
    change 27*x+19=16*z at hw
    change 6561*y+46287=28871*((x+5)/4) at l
    apply finish [false, true, true, true] true z y
    change 6561*(27*y+38)+16*46287 = 16*(28871*((z+5)/4))
    linarith only [hw, l, div4 hu, div4 hv]
  | @r8 x z hw =>
    change 4 ∣ x+1 at hu
    change 4 ∣ z+1 at hv
    change 847288609443*x+1675196122447=17179869184*z at hw
    change 6561*y+46287=28871*((x+5)/4) at l
    apply finish [true, false, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, false, false, true, true, false, false, true, true, true, true, true, true, true, true, true] true z y
    change 6561*(847288609443*y+3133181416421)+17179869184*46287 = 17179869184*(28871*((z+5)/4))
    linarith only [hw, l, div4 hu, div4 hv]
  | @r9 x z hw =>
    change 4 ∣ x+1 at hu
    change 4 ∣ z+1 at hv
    change 3486784401*x+6785622325=268435456*z at hw
    change 6561*y+46287=28871*((x+5)/4) at l
    apply finish [true, false, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, false, false, true, false, true, true, true] false z y
    change 59049*(387420489*y+1260139343)+67108864*295245 = 67108864*(28871*(z+5))
    linarith only [hw, l, div4 hu, div4 hv]
  | @r10 x z hw =>
    change 4 ∣ x+1 at hu
    change 4 ∣ z+1 at hv
    change 617673396283947*x+1418682087849463=17592186044416*z at hw
    change 6561*y+46287=28871*((x+5)/4) at l
    apply finish [true, false, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, false, false, false, true, false, false, true, true, true, true, false, true, true, true, true, false, true, false, true, true, false, true, true, true] false z y
    change 59049*(68630377364883*y+268848907096949)+4398046511104*295245 = 4398046511104*(28871*(z+5))
    linarith only [hw, l, div4 hu, div4 hv]

private theorem ent0_5 {m z : ℕ} (source : 59049*m+131405=32768*z)
    (next : 4 ∣ z+1) : Entry m (false,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 59049*m+164173=131072*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 131067 59048 (by decide) (by decide) (by decide) eq
  refine ⟨115479+115484*t,0,115479+115484*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[])
    change 1*(115479+115484*t)+0=1*(115479+115484*t)
    ring
  · change 59049*(115479+115484*t)+295245=28871*(z+5)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent1_0 {m z : ℕ} (source : 177147*m+321859=65536*z)
    (next : 4 ∣ z+1) : Entry m (false,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 177147*m+387395=262144*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 174759 118097 (by decide) (by decide) (by decide) eq
  refine ⟨153975+230968*t,1,230963+346452*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true])
    change 3*(153975+230968*t)+1=2*(230963+346452*t)
    ring
  · change 59049*(230963+346452*t)+295245=28871*(z+5)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent1_1 {m z : ℕ} (source : 1594323*m+3460607=524288*z)
    (next : 4 ∣ z+1) : Entry m (false,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 1594323*m+3984895=2097152*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 1786459 1358126 (by decide) (by decide) (by decide) eq
  refine ⟨1770751+2078712*t,1,2656127+3118068*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true])
    change 3*(1770751+2078712*t)+1=2*(2656127+3118068*t)
    ring
  · change 59049*(2656127+3118068*t)+295245=28871*(z+5)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent1_2 {m z : ℕ} (source : 14348907*m+35656471=4194304*z)
    (next : 4 ∣ z+1) : Entry m (false,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 14348907*m+39850775=16777216*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 1587963 1358126 (by decide) (by decide) (by decide) eq
  refine ⟨1399111+14781952*t,7,2656127+28062612*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, true, false, true, false, true])
    change 243*(1399111+14781952*t)+283=128*(2656127+28062612*t)
    ring
  · change 59049*(2656127+28062612*t)+295245=28871*(z+5)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent1_3 {m z : ℕ} (source : 129140163*m+356996303=33554432*z)
    (next : 4 ∣ z+1) : Entry m (false,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 129140163*m+390550735=134217728*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 16324603 15707033 (by decide) (by decide) (by decide) eq
  refine ⟨14383166+118255616*t,10,30718739+252563508*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[false, true, true, true, true, true, false, true, false, true])
    change 2187*(14383166+118255616*t)+4694=1024*(30718739+252563508*t)
    ring
  · change 59049*(30718739+252563508*t)+295245=28871*(z+5)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent1_4 {m z : ℕ} (source : 1162261467*m+3501671239=268435456*z)
    (next : 4 ∣ z+1) : Entry m (false,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 1162261467*m+3770106695=1073741824*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 372424699 403127522 (by decide) (by decide) (by decide) eq
  refine ⟨184575007+532150272*t,9,788409263+2273071572*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, true, true, true, false, true, false, true])
    change 2187*(184575007+532150272*t)+2347=512*(788409263+2273071572*t)
    ring
  · change 59049*(788409263+2273071572*t)+295245=28871*(z+5)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent2_0 {m z : ℕ} (source : 531441*m+820865=131072*z)
    (next : 4 ∣ z+1) : Entry m (false,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 531441*m+951937=524288*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 466031 472391 (by decide) (by decide) (by decide) eq
  refine ⟨410607+461936*t,2,923867+1039356*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true])
    change 9*(410607+461936*t)+5=4*(923867+1039356*t)
    ring
  · change 59049*(923867+1039356*t)+295245=28871*(z+5)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent2_1 {m z : ℕ} (source : 4782969*m+9224125=1048576*z)
    (next : 4 ∣ z+1) : Entry m (false,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 4782969*m+10272701=4194304*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 880283 1003832 (by decide) (by decide) (by decide) eq
  refine ⟨775593+3695488*t,5,1963223+9354204*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, false, true, true, true])
    change 81*(775593+3695488*t)+103=32*(1963223+9354204*t)
    ring
  · change 59049*(1963223+9354204*t)+295245=28871*(z+5)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent2_2 {m z : ℕ} (source : 43046721*m+97707845=8388608*z)
    (next : 4 ∣ z+1) : Entry m (false,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 43046721*m+106096453=33554432*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 30608635 39267584 (by decide) (by decide) (by decide) eq
  refine ⟨26968441+29563904*t,8,76796855+84187836*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, false, true, true, false, true, true, true])
    change 729*(26968441+29563904*t)+1391=256*(76796855+84187836*t)
    ring
  · change 59049*(76796855+84187836*t)+295245=28871*(z+5)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent2_3 {m z : ℕ} (source : 387420489*m+996896365=67108864*z)
    (next : 4 ∣ z+1) : Entry m (false,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 387420489*m+1064005229=268435456*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 27207675 39267584 (by decide) (by decide) (by decide) eq
  refine ⟨23971947+236511232*t,11,76796855+757690524*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, false, true, false, true, true, false, true, true, true])
    change 6561*(23971947+236511232*t)+14773=2048*(76796855+757690524*t)
    ring
  · change 59049*(76796855+757690524*t)+295245=28871*(z+5)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent2_4 {m z : ℕ} (source : 3486784401*m+9912273365=536870912*z)
    (next : 4 ∣ z+1) : Entry m (false,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 3486784401*m+10449144277=2147483648*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 1694449659 2751211007 (by decide) (by decide) (by decide) eq
  refine ⟨1417120795+1796007168*t,6,5380630523+6819214716*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, false, true, true, true])
    change 243*(1417120795+1796007168*t)+287=64*(5380630523+6819214716*t)
    ring
  · change 59049*(5380630523+6819214716*t)+295245=28871*(z+5)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent3_0 {m z : ℕ} (source : 1162261467*m+2381213219=134217728*z)
    (next : 4 ∣ z+1) : Entry m (false,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 1162261467*m+2515430947=536870912*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 376052391 814108562 (by decide) (by decide) (by decide) eq
  refine ⟨331329607+473022464*t,12,1592177903+2273071572*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, true, false, true, false, true, true, false, true, true, true])
    change 19683*(331329607+473022464*t)+36107=4096*(1592177903+2273071572*t)
    ring
  · change 59049*(1592177903+2273071572*t)+295245=28871*(z+5)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent3_1 {m z : ℕ} (source : 10460353203*m+24861013087=1073741824*z)
    (next : 4 ∣ z+1) : Entry m (false,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 10460353203*m+25934754911=4294967296*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 4152017499 10112200298 (by decide) (by decide) (by decide) eq
  refine ⟨4115509319+4257202176*t,12,19776750479+20457644148*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, true, false, true, false, true, true, false, true, true, true])
    change 19683*(4115509319+4257202176*t)+36107=4096*(19776750479+20457644148*t)
    ring
  · change 59049*(19776750479+20457644148*t)+295245=28871*(z+5)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent3_2 {m z : ℕ} (source : 94143178827*m+251189870711=8589934592*z)
    (next : 4 ∣ z+1) : Entry m (false,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 94143178827*m+259779805303=34359738368*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 18961677051 51953613110 (by decide) (by decide) (by decide) eq
  refine ⟨16706621647+30273437696*t,18,101607327071+184118797332*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, true, true, false, false, true, true, true, false, true, false, true, true, false, true, true, true])
    change 1594323*(16706621647+30273437696*t)+3590243=262144*(101607327071+184118797332*t)
    ring
  · change 59049*(101607327071+184118797332*t)+295245=28871*(z+5)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent3_3 {m z : ℕ} (source : 847288609443*m+2480234859823=68719476736*z)
    (next : 4 ∣ z+1) : Entry m (false,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 847288609443*m+2548954336559=274877906944*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 169564772347 522669507245 (by decide) (by decide) (by decide) eq
  refine ⟨149398942334+242187501568*t,21,1022201313731+1657069175988*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[false, true, true, true, true, true, true, false, false, true, true, true, false, true, false, true, true, false, true, true, true])
    change 14348907*(149398942334+242187501568*t)+44665174=2097152*(1022201313731+1657069175988*t)
    ring
  · change 59049*(1022201313731+1657069175988*t)+295245=28871*(z+5)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent3_4 {m z : ℕ} (source : 7625597484987*m+24078321925799=549755813888*z)
    (next : 4 ∣ z+1) : Entry m (false,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 7625597484987*m+24628077739687=2199023255552*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 1616739745787 5606401163903 (by decide) (by decide) (by decide) eq
  refine ⟨801261975871+1089843757056*t,20,10964616369659+14913622583892*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, true, true, true, true, false, false, true, true, true, false, true, false, true, true, false, true, true, true])
    change 14348907*(801261975871+1089843757056*t)+22332587=1048576*(10964616369659+14913622583892*t)
    ring
  · change 59049*(10964616369659+14913622583892*t)+295245=28871*(z+5)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent4_0 {m z : ℕ} (source : 129140163*m+212307059=8388608*z)
    (next : 4 ∣ z+1) : Entry m (true,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 129140163*m+220695667=33554432*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 23231599 89410922 (by decide) (by decide) (by decide) eq
  refine ⟨20468734+29563904*t,10,393443486+568267893*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[false, true, true, true, true, true, true, true, true, true])
    change 19683*(20468734+29563904*t)+38342=1024*(393443486+568267893*t)
    ring
  · change 6561*(393443486+568267893*t)+46287=28871*((z+5)/4)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent4_1 {m z : ℕ} (source : 1162261467*m+2344157287=67108864*z)
    (next : 4 ∣ z+1) : Entry m (true,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 1162261467*m+2411266151=268435456*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 110128795 476831411 (by decide) (by decide) (by decide) eq
  refine ⟨97031507+236511232*t,13,2098247165+5114411037*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, false, false, true, true, true, true, true, true, true, true, true])
    change 177147*(97031507+236511232*t)+405151=8192*(2098247165+5114411037*t)
    ring
  · change 6561*(2098247165+5114411037*t)+46287=28871*((z+5)/4)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent4_2 {m z : ℕ} (source : 10460353203*m+24564565631=536870912*z)
    (next : 4 ∣ z+1) : Entry m (true,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 10460353203*m+25101436543=2147483648*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 1529548027 7450400213 (by decide) (by decide) (by decide) eq
  refine ⟨1347643465+1892089856*t,16,32784713387+46029699333*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, false, true, true, true, false, false, true, true, true, true, true, true, true, true, true])
    change 1594323*(1347643465+1892089856*t)+4481237=65536*(32784713387+46029699333*t)
    ring
  · change 6561*(32784713387+46029699333*t)+46287=28871*((z+5)/4)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent4_3 {m z : ℕ} (source : 94143178827*m+248818291063=4294967296*z)
    (next : 4 ∣ z+1) : Entry m (true,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 94143178827*m+253113258359=17179869184*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 7086221307 38831459822 (by decide) (by decide) (by decide) eq
  refine ⟨6243478251+15136718848*t,19,170873811386+414267293997*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, false, true, false, true, true, true, false, false, true, true, true, true, true, true, true, true, true])
    change 14348907*(6243478251+15136718848*t)+43821511=524288*(170873811386+414267293997*t)
    ring
  · change 6561*(170873811386+414267293997*t)+46287=28871*((z+5)/4)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent4_4 {m z : ℕ} (source : 847288609443*m+2461262222639=34359738368*z)
    (next : 4 ∣ z+1) : Entry m (true,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 847288609443*m+2495621961007=137438953472*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 113195827195 697833711611 (by decide) (by decide) (by decide) eq
  refine ⟨94669180471+114944458752*t,14,3070744869365+3728405645973*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, true, false, false, true, true, true, true, true, true, true, true, true])
    change 531441*(94669180471+114944458752*t)+987449=16384*(3070744869365+3728405645973*t)
    ring
  · change 6561*(3070744869365+3728405645973*t)+46287=28871*((z+5)/4)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent5_0 {m z : ℕ} (source : 3486784401*m+4152119569=67108864*z)
    (next : 4 ∣ z+1) : Entry m (true,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 3486784401*m+4219228433=268435456*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 146072191 1897373204 (by decide) (by decide) (by decide) eq
  refine ⟨128700263+236511232*t,13,8349193988+15343233111*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, true, false, true, true, true, true, true, true, true, true, true])
    change 531441*(128700263+236511232*t)+680713=8192*(8349193988+15343233111*t)
    ring
  · change 6561*(8349193988+15343233111*t)+46287=28871*((z+5)/4)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent5_1 {m z : ℕ} (source : 31381059609*m+50650878557=536870912*z)
    (next : 4 ∣ z+1) : Entry m (true,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 31381059609*m+51187749469=2147483648*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 129841947 1897373204 (by decide) (by decide) (by decide) eq
  refine ⟨114400233+1892089856*t,16,8349193988+138089097999*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true])
    change 4782969*(114400233+1892089856*t)+9165791=65536*(8349193988+138089097999*t)
    ring
  · change 6561*(8349193988+138089097999*t)+46287=28871*((z+5)/4)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent5_2 {m z : ℕ} (source : 282429536481*m+562112326501=4294967296*z)
    (next : 4 ∣ z+1) : Entry m (true,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 282429536481*m+566407293797=17179869184*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 3933163771 64659492422 (by decide) (by decide) (by decide) eq
  refine ⟨3465404395+15136718848*t,19,284527389986+1242801881991*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true])
    change 43046721*(3465404395+15136718848*t)+97241173=524288*(284527389986+1242801881991*t)
    ring
  · change 6561*(284527389986+1242801881991*t)+46287=28871*((z+5)/4)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent5_3 {m z : ℕ} (source : 2541865828329*m+5909046294413=34359738368*z)
    (next : 4 ∣ z+1) : Entry m (true,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 2541865828329*m+5943406032781=137438953472*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 95122114555 1759236711308 (by decide) (by decide) (by decide) eq
  refine ⟨83809526651+121093750784*t,22,7741338681932+11185216937919*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, false, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true])
    change 387420489*(83809526651+121093750784*t)+993162989=4194304*(7741338681932+11185216937919*t)
    ring
  · change 6561*(7741338681932+11185216937919*t)+46287=28871*((z+5)/4)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent5_4 {m z : ℕ} (source : 22876792454961*m+59981699496949=274877906944*z)
    (next : 4 ∣ z+1) : Entry m (true,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 22876792454961*m+60256577403893=1099511627776*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 84552990715 1759236711308 (by decide) (by decide) (by decide) eq
  refine ⟨55873017767+726562504704*t,23,7741338681932+100666952441271*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, true, false, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true])
    change 1162261467*(55873017767+726562504704*t)+2373746467=8388608*(7741338681932+100666952441271*t)
    ring
  · change 6561*(7741338681932+100666952441271*t)+46287=28871*((z+5)/4)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent6_0 {m z : ℕ} (source : 10460353203*m+16221057787=268435456*z)
    (next : 4 ∣ z+1) : Entry m (true,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 10460353203*m+16489493243=1073741824*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 512908647 4996737116 (by decide) (by decide) (by decide) eq
  refine ⟨451909959+946044928*t,15,21987623420+46029699333*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, true, false, true, false, true, true, true, true, true, true, true, true, true])
    change 1594323*(451909959+946044928*t)+2663803=32768*(21987623420+46029699333*t)
    ring
  · change 6561*(21987623420+46029699333*t)+46287=28871*((z+5)/4)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent6_1 {m z : ℕ} (source : 94143178827*m+182070228311=2147483648*z)
    (next : 4 ∣ z+1) : Entry m (true,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 94143178827*m+184217711959=8589934592*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 7136979035 78219209537 (by decide) (by decide) (by decide) eq
  refine ⟨6288199515+7568359424*t,18,344195518751+414267293997*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true])
    change 14348907*(6288199515+7568359424*t)+29282039=262144*(344195518751+414267293997*t)
    ring
  · change 6561*(344195518751+414267293997*t)+46287=28871*((z+5)/4)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent6_2 {m z : ℕ} (source : 847288609443*m+1927277720623=17179869184*z)
    (next : 4 ∣ z+1) : Entry m (true,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 847288609443*m+1944457589807=68719476736*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 13979478779 172362388364 (by decide) (by decide) (by decide) eq
  refine ⟨12316941278+60546875392*t,21,758462812748+3728405645973*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true])
    change 129140163*(12316941278+60546875392*t)+377745382=2097152*(758462812748+3728405645973*t)
    ring
  · change 6561*(758462812748+3728405645973*t)+46287=28871*((z+5)/4)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent6_3 {m z : ℕ} (source : 7625597484987*m+19654664812199=137438953472*z)
    (next : 4 ∣ z+1) : Entry m (true,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 7625597484987*m+19792103765671=549755813888*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 317846099963 4408805435579 (by decide) (by decide) (by decide) eq
  refine ⟨280045616211+484375003136*t,24,19400491042613+33555650813757*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, false, false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true])
    change 1162261467*(280045616211+484375003136*t)+3667663871=16777216*(19400491042613+33555650813757*t)
    ring
  · change 6561*(19400491042613+33555650813757*t)+46287=28871*((z+5)/4)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem ent6_4 {m z : ℕ} (source : 68630377364883*m+195365305922527=1099511627776*z)
    (next : 4 ∣ z+1) : Entry m (true,z) := by
  obtain ⟨q,hq⟩ := next
  have eq : 68630377364883*m+196464817550303=4398046511104*q := by linarith only [source,hq]
  obtain ⟨t,hm,hq'⟩ := parameter 3703232708603 57787987830488 (by decide) (by decide) (by decide) eq
  refine ⟨2064752233967+2452148453376*t,20,254290046738912+302000857323813*t,by linarith only [Nat.zero_le t],by linarith only [hm,Nat.zero_le t],?_,?_⟩
  · apply realizes (w:=[true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true])
    change 129140163*(2064752233967+2452148453376*t)+188872691=1048576*(254290046738912+302000857323813*t)
    ring
  · change 6561*(254290046738912+302000857323813*t)+46287=28871*((z+5)/4)
    have hd : 4*((z+5)/4)=z+5 := div4 ⟨q,hq⟩
    linarith only [hq,hq',hd]

private theorem boot {m x : ℕ} {u : Node} {t : ℕ} (ht : t < 5)
    (pre : 8^t * (x+5) = 9^t * (m+5)) (step : Step (false,x) u) (next : 4 ∣ u.2+1) :
    (u.1 = false ∧ 8^(t+1)*(u.2+5)=9^(t+1)*(m+5)) ∨ Entry m u := by
  cases step with
  | @r0 x z h =>
    change 9*x+5=8*z at h
    left
    refine ⟨rfl,?_⟩
    change 8^(t+1)*(z+5)=9^(t+1)*(m+5)
    rw [pow_succ,pow_succ]
    nlinarith only [pre,congrArg (fun n : ℕ => 8^t*n) h]
  | @r1 x z h =>
    right
    change 177147*x+321859=65536*z at h
    change 4 ∣ z+1 at next
    interval_cases t
    · change 1*(x+5)=1*(m+5) at pre
      exact ent1_0 (m:=m) (by linarith only [h,pre]) next
    · change 8*(x+5)=9*(m+5) at pre
      exact ent1_1 (m:=m) (by linarith only [h,pre]) next
    · change 64*(x+5)=81*(m+5) at pre
      exact ent1_2 (m:=m) (by linarith only [h,pre]) next
    · change 512*(x+5)=729*(m+5) at pre
      exact ent1_3 (m:=m) (by linarith only [h,pre]) next
    · change 4096*(x+5)=6561*(m+5) at pre
      exact ent1_4 (m:=m) (by linarith only [h,pre]) next
  | @r2 x z h =>
    right
    change 531441*x+820865=131072*z at h
    change 4 ∣ z+1 at next
    interval_cases t
    · change 1*(x+5)=1*(m+5) at pre
      exact ent2_0 (m:=m) (by linarith only [h,pre]) next
    · change 8*(x+5)=9*(m+5) at pre
      exact ent2_1 (m:=m) (by linarith only [h,pre]) next
    · change 64*(x+5)=81*(m+5) at pre
      exact ent2_2 (m:=m) (by linarith only [h,pre]) next
    · change 512*(x+5)=729*(m+5) at pre
      exact ent2_3 (m:=m) (by linarith only [h,pre]) next
    · change 4096*(x+5)=6561*(m+5) at pre
      exact ent2_4 (m:=m) (by linarith only [h,pre]) next
  | @r3 x z h =>
    right
    change 1162261467*x+2381213219=134217728*z at h
    change 4 ∣ z+1 at next
    interval_cases t
    · change 1*(x+5)=1*(m+5) at pre
      exact ent3_0 (m:=m) (by linarith only [h,pre]) next
    · change 8*(x+5)=9*(m+5) at pre
      exact ent3_1 (m:=m) (by linarith only [h,pre]) next
    · change 64*(x+5)=81*(m+5) at pre
      exact ent3_2 (m:=m) (by linarith only [h,pre]) next
    · change 512*(x+5)=729*(m+5) at pre
      exact ent3_3 (m:=m) (by linarith only [h,pre]) next
    · change 4096*(x+5)=6561*(m+5) at pre
      exact ent3_4 (m:=m) (by linarith only [h,pre]) next
  | @r4 x z h =>
    right
    change 129140163*x+212307059=8388608*z at h
    change 4 ∣ z+1 at next
    interval_cases t
    · change 1*(x+5)=1*(m+5) at pre
      exact ent4_0 (m:=m) (by linarith only [h,pre]) next
    · change 8*(x+5)=9*(m+5) at pre
      exact ent4_1 (m:=m) (by linarith only [h,pre]) next
    · change 64*(x+5)=81*(m+5) at pre
      exact ent4_2 (m:=m) (by linarith only [h,pre]) next
    · change 512*(x+5)=729*(m+5) at pre
      exact ent4_3 (m:=m) (by linarith only [h,pre]) next
    · change 4096*(x+5)=6561*(m+5) at pre
      exact ent4_4 (m:=m) (by linarith only [h,pre]) next
  | @r5 x z h =>
    right
    change 3486784401*x+4152119569=67108864*z at h
    change 4 ∣ z+1 at next
    interval_cases t
    · change 1*(x+5)=1*(m+5) at pre
      exact ent5_0 (m:=m) (by linarith only [h,pre]) next
    · change 8*(x+5)=9*(m+5) at pre
      exact ent5_1 (m:=m) (by linarith only [h,pre]) next
    · change 64*(x+5)=81*(m+5) at pre
      exact ent5_2 (m:=m) (by linarith only [h,pre]) next
    · change 512*(x+5)=729*(m+5) at pre
      exact ent5_3 (m:=m) (by linarith only [h,pre]) next
    · change 4096*(x+5)=6561*(m+5) at pre
      exact ent5_4 (m:=m) (by linarith only [h,pre]) next
  | @r6 x z h =>
    right
    change 10460353203*x+16221057787=268435456*z at h
    change 4 ∣ z+1 at next
    interval_cases t
    · change 1*(x+5)=1*(m+5) at pre
      exact ent6_0 (m:=m) (by linarith only [h,pre]) next
    · change 8*(x+5)=9*(m+5) at pre
      exact ent6_1 (m:=m) (by linarith only [h,pre]) next
    · change 64*(x+5)=81*(m+5) at pre
      exact ent6_2 (m:=m) (by linarith only [h,pre]) next
    · change 512*(x+5)=729*(m+5) at pre
      exact ent6_3 (m:=m) (by linarith only [h,pre]) next
    · change 4096*(x+5)=6561*(m+5) at pre
      exact ent6_4 (m:=m) (by linarith only [h,pre]) next

theorem entrance {m : ℕ} {x : ℕ → Node} (x₀ : x 0 = (false,m))
    (walk : ∀ i, Step (x i) (x (i+1))) : ∃ i, Entry m (x i) := by
  have h (t : ℕ) (ht : t ≤ 5) :
      ((x t).1 = false ∧ 8^t*((x t).2+5) = 9^t*(m+5)) ∨ ∃ i, Entry m (x i) := by
    induction t with
    | zero => left; rw [x₀]; simp
    | succ t ih =>
      rcases ih (by omega) with ⟨hs,he⟩ | done
      · have step : Step (false,(x t).2) (x (t+1)) := by
          rw [← hs]
          exact walk t
        rcases boot ht he step (start (walk (t+1))) with hh | hy
        · exact Or.inl hh
        · exact Or.inr ⟨t+1,hy⟩
      · exact Or.inr done
  rcases h 5 le_rfl with ⟨hs,he⟩ | done
  · refine ⟨5,?_⟩
    change 32768*((x 5).2+5)=59049*(m+5) at he
    have p := ent0_5 (m:=m) (by linarith only [he]) (start (walk 5))
    rw [← hs] at p
    exact p
  · exact done

/-- A positive start in the eleven-row language always gives a strictly
smaller positive integer with unbounded orbit. -/
theorem smaller {m : ℕ} (h : Pattern m) :
    ∃ a : ℕ, 0 < a ∧ a < m ∧ HasUnboundedOrbit a := by
  obtain ⟨x,hx,walk⟩ := h
  obtain ⟨i,hi⟩ := entrance hx walk
  apply transfer Prod.snd (L:=Link) (x:=x)
    (R:=fun u v => Step u v ∧ ∃ w, Step v w)
    (fun j => ⟨walk j,x (j+2),walk (j+1)⟩) (fun u v s => growth u v s.1)
  · rintro u v y ⟨s,w,sw⟩ hy
    exact advance s sw hy
  · intro B
    refine ⟨59049*(B+5),?_⟩
    rintro ⟨s,z⟩ y hz hl
    change 59049*(B+5) ≤ z at hz
    have hd : z+5 ≤ 4*((z+5)/4)+3 := by clear hz hl; omega
    cases s
    · change 59049*y+295245=28871*(z+5) at hl
      linarith only [hl,hz,Nat.zero_le B]
    · change 6561*y+46287=28871*((z+5)/4) at hl
      linarith only [hl,hz,hd,Nat.zero_le B]
  · exact ⟨i, hi⟩

theorem remaining :
    NoDivergentOrbit ↔ ∀ m, 0 < m → ¬ Pattern m → HasBoundedOrbit m := by
  refine ⟨fun h m hm _ => h m hm,?_⟩
  intro h m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases pat : Pattern m
    · obtain ⟨a,ha,lt,hu⟩ := smaller pat
      exact False.elim (((hasUnboundedOrbit_iff_not_hasBoundedOrbit a).mp hu) (ih a lt ha))
    · exact h m hm pat

end CollatzConjecture.HartRunGraph

#print axioms CollatzConjecture.HartRunGraph.growth
#print axioms CollatzConjecture.HartRunGraph.advance
#print axioms CollatzConjecture.HartRunGraph.entrance
#print axioms CollatzConjecture.HartRunGraph.smaller
#print axioms CollatzConjecture.HartRunGraph.remaining
