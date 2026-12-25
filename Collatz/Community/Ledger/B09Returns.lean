import Collatz.Community.Ledger.B09PowerLadder

/-!
Three exact lower-power returns after a long run of halvings.
Each uses a single bottom purchase in addition to B09PowerLadder.block.
-/
namespace CollatzConjecture.B09ZeroReturn
open AdjacentSmoothTransport B09Transfer B09Order B09DoubleGap
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
variable {P : ℕ → Prop} {W : ℕ → ℕ}
  (inv : ∀ n, P n ↔ P (shortcutStep n))

private theorem ratio {b H D : ℕ} (le : b≤H) (ok : 3^H ≤ 4*D*2^H) :
    3^b ≤ 4*D*2^b := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<(2:ℕ)^(H-b) by positivity)
  calc
    _ ≤ 3^b*3^(H-b) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) _)
    _ = 3^H := by rw [← pow_add,Nat.add_sub_of_le le]
    _ ≤ _ := by rw [Nat.mul_assoc (4*D),← pow_add,Nat.add_sub_of_le le]; exact ok

def Gate (P : ℕ → Prop) (p s D : ℕ) :=
  ∀ u : ℕ, 0<u → 2^s ∣ 3^p*u-1 →
  ∃ c, 0<c ∧ (c%288=244 ∨ c%144=91) ∧ D*c<3^p*u ∧
    (Q P c → (P (3^p*u-1) ↔ P (u-1)))

include inv

private theorem liftGate {p s D H : ℕ} (gate : Gate P p s D)
    (hp : 3≤p) (dp : 0<D) (ok : 3^H≤4*D*2^H)
    (face : Face W) (j : ℕ) (prior : Below W P (b9 j))
    (b q : ℕ) (scale : 48341+59049*j=2^b*q)
    (lo : p+7 ≤ b) (hi : b ≤ H) (run : 2^s ∣ 3^b*q-1) :
    Q P (b9 j) := by
  have pos : 0<q := by
    by_contra! z
    rw [show q=0 by omega,Nat.mul_zero] at scale
    omega
  let u := 3^(b-p)*q
  have rep : 3^b*q=3^p*u := by
    unfold u
    rw [← Nat.mul_assoc, ← pow_add,Nat.add_sub_of_le (show p≤b by omega)]
  rw [rep] at run
  obtain ⟨c,cp,cb,small,link⟩ := gate u (by unfold u;positivity) run
  rw [← rep] at small link
  have fee : c<b9 j := by
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    calc
      _ < 3^b*q := small
      _ ≤ 4*D*2^b*q := Nat.mul_le_mul_right _ (ratio hi ok)
      _ = D*(4*(48341+59049*j)) := by rw [scale]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by unfold b9;omega)
  have pay : Q P c := by
    apply prior c cp (by omega)
    rw [face c (Or.inr cb),face (b9 j) (Or.inl (by unfold b9;omega))]
    exact fee
  have lower : P (u-1) ↔ P q :=
    B09PowerLadder.block inv face j prior b q (b-p) scale (by omega) (by omega)
  rw [nine inv j]
  unfold Near
  have eq : 48340+59049*j=2^b*q-1 := by omega
  have a : P (48340+59049*j) ↔ P (48341+59049*j) := by
    rw [eq,scale,shortcutLabel_two_pow_mul_sub_one inv b q,
      shortcutLabel_two_pow_mul inv b q]
    exact (link pay).trans lower
  rw [← Nat.add_assoc, ← Nat.add_assoc 2]
  exact a

private theorem gate18 : Gate P 10 18 839808 := by
  intro x pos run
  change 262144 ∣ 59049*x-1 at run
  obtain ⟨w,hw⟩:=run
  have h : 59049*x=1+262144*w := by omega
  have lin : x+262144*(16469*x)=73113+262144*(73113*w) := by omega
  have md := congrArg (fun n : ℕ => n%262144) lin
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at md
  change x%262144=73113 at md
  obtain ⟨t,rfl⟩ : ∃ t,x=73113+262144*t :=
    ⟨x/262144,by rw [←md,Nat.mod_add_div]⟩
  clear md h hw lin
  refine ⟨5140+18432*t,by omega,by omega,by omega,?_⟩
  intro pay
  unfold Q at pay
  have lo := shortcutLabel_add_mul_of_eq (k:=3) (r:=5140) (y:=1928) (c:=1)
    (β:=18432) (γ:=6912) (u:=2304) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have hi := shortcutLabel_add_mul_of_eq (k:=11) (r:=46259) (y:=16469) (c:=6)
    (β:=165888) (γ:=59049) (u:=81) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have aa := shortcutLabel_add_mul_of_eq (k:=10) (r:=73112) (y:=1928) (c:=3)
    (β:=262144) (γ:=6912) (u:=256) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have bb := shortcutLabel_two_pow_mul inv 18 (16469+59049*t)
  rw [show 9*(5140+18432*t)-1=46259+165888*t by omega, lo, hi] at pay
  rw [show 3^10*(73113+262144*t)-1=2^18*(16469+59049*t) by omega,
    show 73113+262144*t-1=73112+262144*t by omega, bb, aa]
  exact pay.symm

theorem close18 (face : Face W) (j : ℕ) (prior : Below W P (b9 j))
    (b q : ℕ) (scale : 48341+59049*j=2^b*q)
    (lo : 17≤b) (hi : b≤37) (run : 2^18 ∣ 3^b*q-1) :
    Q P (b9 j) :=
  liftGate inv (gate18 inv) (by decide) (by decide) (H:=37) (by decide)
    face j prior b q scale lo hi run

#print axioms close18

private theorem gate26 : Gate P 10 26 254803968 := by
  intro x pos run
  change 67108864 ∣ 59049*x-1 at run
  obtain ⟨w,hw⟩:=run
  have h : 59049*x=1+67108864*w := by omega
  have lin : x+67108864*(11828*x)=13442457+67108864*(13442457*w) := by omega
  have md := congrArg (fun n : ℕ => n%67108864) lin
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at md
  change x%67108864=13442457 at md
  obtain ⟨t,rfl⟩ : ∃ t,x=13442457+67108864*t :=
    ⟨x/67108864,by rw [←md,Nat.mod_add_div]⟩
  clear md h hw lin
  refine ⟨3115+15552*t,by omega,by omega,by omega,?_⟩
  intro pay
  unfold Q at pay
  have lo := shortcutLabel_add_mul_of_eq (k:=1) (r:=3115) (y:=4673) (c:=1)
    (β:=15552) (γ:=23328) (u:=7776) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have hi := shortcutLabel_add_mul_of_eq (k:=6) (r:=28034) (y:=11828) (c:=3)
    (β:=139968) (γ:=59049) (u:=2187) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have aa := shortcutLabel_add_mul_of_eq (k:=21) (r:=13442456) (y:=4673) (c:=6)
    (β:=67108864) (γ:=23328) (u:=32) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have bb := shortcutLabel_two_pow_mul inv 26 (11828+59049*t)
  rw [show 9*(3115+15552*t)-1=28034+139968*t by omega, lo, hi] at pay
  rw [show 3^10*(13442457+67108864*t)-1=2^26*(11828+59049*t) by omega,
    show 13442457+67108864*t-1=13442456+67108864*t by omega, bb, aa]
  exact pay.symm

theorem close26 (face : Face W) (j : ℕ) (prior : Below W P (b9 j))
    (b q : ℕ) (scale : 48341+59049*j=2^b*q)
    (lo : 17≤b) (hi : b≤51) (run : 2^26 ∣ 3^b*q-1) :
    Q P (b9 j) :=
  liftGate inv (gate26 inv) (by decide) (by decide) (H:=51) (by decide)
    face j prior b q scale lo hi run

#print axioms close26

private theorem gate44 : Gate P 16 44 25048249270272 := by
  intro x pos run
  change 17592186044416 ∣ 43046721*x-1 at run
  obtain ⟨w,hw⟩:=run
  have h : 43046721*x=1+17592186044416*w := by omega
  have lin : x+17592186044416*(38507267*x)=15737017579713+17592186044416*(15737017579713*w) := by omega
  have md := congrArg (fun n : ℕ => n%17592186044416) lin
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at md
  change x%17592186044416=15737017579713 at md
  obtain ⟨t,rfl⟩ : ∃ t,x=15737017579713+17592186044416*t :=
    ⟨x/17592186044416,by rw [←md,Nat.mod_add_div]⟩
  clear md h hw lin
  refine ⟨27044884+30233088*t,by omega,by omega,by omega,?_⟩
  intro pay
  unfold Q at pay
  have lo := shortcutLabel_add_mul_of_eq (k:=3) (r:=27044884) (y:=10141832) (c:=1)
    (β:=30233088) (γ:=11337408) (u:=3779136) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have hi := shortcutLabel_add_mul_of_eq (k:=9) (r:=243403955) (y:=38507267) (c:=4)
    (β:=272097792) (γ:=43046721) (u:=531441) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have aa := shortcutLabel_add_mul_of_eq (k:=38) (r:=15737017579712) (y:=10141832) (c:=11)
    (β:=17592186044416) (γ:=11337408) (u:=64) inv (by decide +kernel) (by decide +kernel) (by decide) (by decide) t
  have bb := shortcutLabel_two_pow_mul inv 44 (38507267+43046721*t)
  rw [show 9*(27044884+30233088*t)-1=243403955+272097792*t by omega, lo, hi] at pay
  rw [show 3^16*(15737017579713+17592186044416*t)-1=2^44*(38507267+43046721*t) by omega,
    show 15737017579713+17592186044416*t-1=15737017579712+17592186044416*t by omega, bb, aa]
  exact pay.symm

theorem close44 (face : Face W) (j : ℕ) (prior : Below W P (b9 j))
    (b q : ℕ) (scale : 48341+59049*j=2^b*q)
    (lo : 23≤b) (hi : b≤79) (run : 2^44 ∣ 3^b*q-1) :
    Q P (b9 j) :=
  liftGate inv (gate44 inv) (by decide) (by decide) (H:=79) (by decide)
    face j prior b q scale lo hi run

#print axioms close44

end CollatzConjecture.B09ZeroReturn

/-!
Reclaim a ternary factor after any initial segment of the halving run.
The price constant is a parameter so the result works with any paid interval.
-/
namespace CollatzConjecture.B09TernaryCarry
open AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

theorem period (k : ℕ) : 2^(2*3^k) ≡ 1 [MOD 3^(k+1)] := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ (3:ℕ) k,←Nat.mul_assoc,pow_mul]
    have dvd := (Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : 1≤(2:ℕ)) :
      1 ≤ 2^(2*3^k))).mp ih.symm
    obtain ⟨t,ht⟩ := dvd
    have big : 1≤2^(2*3^k) := one_le_pow₀ (by decide)
    have eq : 2^(2*3^k)=1+3^(k+1)*t := by omega
    rw [eq]
    symm
    apply (Nat.modEq_iff_dvd' (one_le_pow₀ (by omega : 1≤1+3^(k+1)*t))).mpr
    refine ⟨t+3^(k+1)*t^2+3^(2*k+1)*t^3,?_⟩
    apply Nat.sub_eq_of_eq_add
    rw [pow_succ (3:ℕ) (k+1),pow_succ (3:ℕ) k,pow_succ (3:ℕ) (2*k),
        Nat.mul_comm 2 k,pow_mul]
    ring

theorem congruence {k s : ℕ} (hs : 2*3^k ∣ s) :
    2^s ≡ 1 [MOD 3^(k+1)] := by
  obtain ⟨t,rfl⟩ := hs
  rw [pow_mul]
  simpa using (period k).pow t

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem smaller {r b s q : ℕ} (rr : 1≤r) (rb : r≤b) (pq : 0<q)
    (hs : 2^s ≡ 1 [MOD 3^r]) (div : 2^s ∣ 3^b*q-1) :
    ∃ y, 0<y ∧ (P (3^b*q-1) ↔ P y) ∧ 2^s*y ≤ 2^r*3^(b-r)*q := by
  obtain ⟨v,hv⟩ := div
  have eq : 3^b*q=2^s*v+1 := by
    have pos : 0<3^b*q := by positivity
    omega
  have dv : 3^r ∣ v+1 := by
    have db : 3^r ∣ 3^b*q := dvd_mul_of_dvd_left (pow_dvd_pow 3 rb) q
    have e := (hs.mul_right v).add_right 1
    rw [one_mul,←eq] at e
    exact (Nat.modEq_zero_iff_dvd.mp ((Nat.modEq_zero_iff_dvd.mpr db).symm.trans e).symm)
  obtain ⟨z,hz⟩ := dv
  have zp : 0<z := by by_contra! h; rw [show z=0 by omega,Nat.mul_zero] at hz; omega
  have rp : 2≤2^r := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) rr
  have two : 2≤2^r*z := le_trans rp (Nat.le_mul_of_pos_right _ zp)
  refine ⟨2^r*z-1,by omega,?_,?_⟩
  · rw [hv, shortcutLabel_two_pow_mul inv s v,
      shortcutLabel_two_pow_mul_sub_one inv r z, ← hz,Nat.add_sub_cancel]
  have bound : 2^r≤3^r := Nat.pow_le_pow_left (by decide) r
  apply Nat.le_of_mul_le_mul_left _ (show 0<(3:ℕ)^r by positivity)
  calc
    _ = 2^s*(3^r*(2^r*z-1)) := by ring
    _ ≤ 2^s*(2^r*v) := by
      apply Nat.mul_le_mul_left
      have rep : 3^r*(2^r*z)=2^r*(v+1) := by rw [hz];ring
      rw [Nat.mul_sub, Nat.mul_one,rep,Nat.mul_add,Nat.mul_one]
      omega
    _ ≤ 2^r*(3^b*q) := by rw [eq];ring_nf;omega
    _ = _ := by
      conv_lhs => rw [←Nat.add_sub_of_le rb,pow_add]
      ring

theorem close {j b q s k C : ℕ}
    (seg : ∀ n, 0<n → C*n<b9 j → (P n ↔ P 1))
    (scale : 48341+59049*j=2^b*q) (br : k+1≤b)
    (hs : 2*3^k ∣ s) (div : 2^s ∣ 3^b*q-1)
    (right : C≤4*2^b)
    (left : C*3^(b-(k+1)) ≤ 4*2^s*2^(b-(k+1))) :
    Q P (b9 j) := by
  have pos : 0<q := by
    by_contra! z
    rw [show q=0 by omega,Nat.mul_zero] at scale
    omega
  have pay : 4*2^b*q<b9 j := by rw [Nat.mul_assoc,←scale];unfold b9;omega
  obtain ⟨y,yp,id,size⟩ := smaller inv (by omega : 1≤k+1) br pos (congruence hs) div
  have fee : C*y<b9 j := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^s)
    calc
      _ = C*(2^s*y) := by ring
      _ ≤ C*(2^(k+1)*3^(b-(k+1))*q) := Nat.mul_le_mul_left _ size
      _ = 2^(k+1)*q*(C*3^(b-(k+1))) := by ring
      _ ≤ 2^(k+1)*q*(4*2^s*2^(b-(k+1))) := Nat.mul_le_mul_left _ left
      _ = 2^s*(4*2^b*q) := by
        rw [show (2:ℕ)^b=2^(k+1)*2^(b-(k+1)) by rw [←pow_add,Nat.add_sub_of_le br]]
        ring
      _ < _ := Nat.mul_lt_mul_of_pos_left pay (by positivity)
  have a := id.trans ((seg y yp fee).trans
    (seg q pos ((Nat.mul_le_mul_right q right).trans_lt pay)).symm)
  rw [nine inv j]
  unfold Near
  rw [←Nat.add_assoc,←Nat.add_assoc 2]
  have eq : 48340+59049*j=2^b*q-1 := by omega
  change P (48340+59049*j) ↔ P (48341+59049*j)
  rw [eq,scale,shortcutLabel_two_pow_mul_sub_one inv b q,shortcutLabel_two_pow_mul inv b q]
  exact a

#print axioms smaller
#print axioms close
end CollatzConjecture.B09TernaryCarry
