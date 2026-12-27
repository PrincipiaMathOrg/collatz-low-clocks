import Collatz.Community.Ledger.TowerClockPlacement

/-!
# Placement of a long descending chain on a canonical tower comparison

A fixed first quotient and a prescribed terminal residue determine a
single dyadic cofactor class. The physical placement remains inside the
same original parent's price band.
-/
namespace CollatzConjecture.TowerDescentPlacement

/-- A chronological list of r exact six-step quotients, including both ends. -/
inductive Chain : ℕ → ℕ → ℕ → Prop
  | nil (z : ℕ) : Chain 0 z z
  | cons {r y u z : ℕ} (eq : 9*y+7=64*u) (rest : Chain r u z) : Chain (r+1) y z

/-- Physical data before and after the descending chain. -/
structure Witness (k w y z : ℕ) : Prop where
  head : 81*(3^(4*k)*w)+43=256*y
  chain : Chain (k+9) y z
  terminal : z%16=9

/-- Every suffix of a chain with the prescribed terminal residue starts
at a positive odd quotient. -/
theorem Chain.positive_odd {r y z : ℕ} (h : Chain r y z) (terminal : z%16=9) :
    0<y ∧ y%2=1 := by
  cases h with
  | nil => omega
  | cons eq _ => constructor <;> omega

/-- Each six-step quotient contracts by a factor of at least six. -/
theorem Chain.shrink {r y z : ℕ} (h : Chain r y z) (zp : 0<z) : 6^r*z ≤ y := by
  induction h with
  | nil => simp
  | @cons r y u z eq rest ih =>
    have tail := ih zp
    have up : 0<u := (Nat.mul_pos (by positivity : 0<6^r) zp).trans_le tail
    have step : 6*u ≤ y := by omega
    calc 6^(r+1)*z=6*(6^r*z) := by rw [pow_succ];ring
         _ ≤ 6*u := Nat.mul_le_mul_left 6 tail
         _ ≤ y := step

theorem Witness.cofactor {k w y z : ℕ} (h : Witness k w y z) : 0<w ∧ w%2=1 := by
  have eq:=h.head
  have crest : (3^(4*k)*w)%2=1 := by omega
  have unit : (3^(4*k))%2=1 := by simp [Nat.pow_mod]
  rw [Nat.mul_mod,unit,Nat.one_mul,Nat.mod_mod] at crest
  omega

theorem Witness.quotients {k w y z : ℕ} (h : Witness k w y z) :
    0<y ∧ y%2=1 ∧ 0<z ∧ z%2=1 ∧ (9*z)%16=1 := by
  obtain ⟨yp,yo⟩:=h.chain.positive_odd h.terminal
  have t:=h.terminal
  exact ⟨yp,yo,by omega,by omega,by omega⟩

theorem Witness.bounds {k w y z : ℕ} (h : Witness k w y z) :
    6^(k+9)*z ≤ y ∧ y ≤ 3^(4*k)*w := by
  have eq:=h.head
  exact ⟨h.chain.shrink h.quotients.2.2.1,by omega⟩

/-- The remaining exponential contraction covers the original rank price. -/
theorem price_of_bounds {k w y z : ℕ} (lower : 6^(k+9)*z ≤ y) (upper : y ≤ 3^(4*k)*w) :
    196609*27*z ≤ 2^(4*k)*w := by
  have factors : (196609*27)*3^(4*k) ≤ 6^(k+9)*2^(4*k) := by
    calc (196609*27)*3^(4*k)=(196609*27)*(3^4)^k := by rw [pow_mul]
         _ ≤ 6^9*(6*2^4)^k := Nat.mul_le_mul (by decide +kernel)
           (Nat.pow_le_pow_left (by decide : (3:ℕ)^4 ≤ 6*2^4) k)
         _ = 6^(k+9)*2^(4*k) := by rw [mul_pow,pow_mul,pow_add];ring
  have paid : 6^(k+9)*(196609*27*z) ≤ 6^(k+9)*(2^(4*k)*w) :=
    calc 6^(k+9)*(196609*27*z)=(196609*27)*(6^(k+9)*z) := by ring
         _ ≤ (196609*27)*(3^(4*k)*w) := Nat.mul_le_mul_left _ (lower.trans upper)
         _ = ((196609*27)*3^(4*k))*w := by ring
         _ ≤ (6^(k+9)*2^(4*k))*w := Nat.mul_le_mul_right _ factors
         _ = 6^(k+9)*(2^(4*k)*w) := by ring
  exact Nat.le_of_mul_le_mul_left paid (by positivity)

theorem Witness.price {k w y z : ℕ} (h : Witness k w y z) :
    196609*27*z ≤ 2^(4*k)*w := price_of_bounds h.bounds.1 h.bounds.2

private theorem linear_class {p a b t : ℕ} (pp : 0<p) (cp : p.Coprime a) :
    ∃ r<p, ∀ i, b+a*i ≡ t [MOD p] ↔ i ≡ r [MOD p] := by
  let f (i : Fin p) : Fin p:=⟨(b+a*i.val)%p,Nat.mod_lt _ pp⟩
  have cancel {u v : ℕ} (h : b+a*u ≡ b+a*v [MOD p]) : u ≡ v [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime cp (Nat.ModEq.add_left_cancel' b h)
  have inj : Function.Injective f := by
    intro u v e
    exact Fin.ext ((cancel (congrArg Fin.val e)).eq_of_lt_of_lt u.isLt v.isLt)
  obtain ⟨r,e⟩:=Finite.surjective_of_injective inj ⟨t%p,Nat.mod_lt _ pp⟩
  have res : b+a*r.val ≡ t [MOD p] := congrArg Fin.val e
  exact ⟨r.val,r.isLt,fun i => ⟨fun h => cancel (h.trans res.symm),
    fun h => ((h.mul_left a).add_left b).trans res⟩⟩

private theorem division_class {a b d m s : ℕ} (dp : 0<d) (mp : 0 < m)
    (cp : (d*m).Coprime a) : ∃ r<d*m, ∀ x,
    (∃ y, a*x+b=d*y ∧ y ≡ s [MOD m]) ↔ x ≡ r [MOD d*m] := by
  obtain ⟨r,rp,inv⟩:=linear_class (b:=b) (t:=d*s) (Nat.mul_pos dp mp) cp
  refine ⟨r,rp,fun x => ?_⟩
  rw [←inv,Nat.add_comm b]
  constructor
  · rintro ⟨y,eqn,ph⟩
    rw [eqn];exact ph.mul_left' d
  · intro h
    obtain ⟨y,eqn⟩:=Nat.modEq_zero_iff_dvd.mp ((h.of_dvd (dvd_mul_right d m)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d s)))
    exact ⟨y,eqn,Nat.ModEq.mul_left_cancel' dp.ne' (eqn ▸ h)⟩

private def Ends (r y : ℕ) : Prop := ∃ z, Chain r y z ∧ z%16=9

private theorem ends_succ (r y : ℕ) : Ends (r+1) y ↔ ∃ u, 9*y+7=64*u ∧ Ends r u := by
  constructor
  · rintro ⟨z,h,t⟩
    cases h with
    | cons e rest => exact ⟨_,e,z,rest,t⟩
  · rintro ⟨u,e,z,rest,t⟩
    exact ⟨z,Chain.cons e rest,t⟩

/-- Exactly one dyadic class realizes a chain with the given length and
the prescribed terminal residue. -/
theorem chain_class (r : ℕ) : ∃ s<2^(6*r+4), ∀ y,
    (∃ z, Chain r y z ∧ z%16=9) ↔ y ≡ s [MOD 2^(6*r+4)] := by
  induction r with
  | zero =>
    refine ⟨9,by decide,?_⟩
    intro y
    constructor
    · rintro ⟨z,h,t⟩;cases h;exact t
    · intro h;exact ⟨y,Chain.nil y,h⟩
  | succ r ih =>
    obtain ⟨s,_,old⟩:=ih
    have per : 2^(6*(r+1)+4)=64*2^(6*r+4) := by
      rw [show 6*(r+1)+4=6+(6*r+4) by omega,pow_add];rfl
    have cp : (64*2^(6*r+4)).Coprime 9 := per ▸ (by decide : Nat.Coprime 2 9).pow_left _
    obtain ⟨t,tp,pre⟩:=division_class (a:=9) (b:=7) (s:=s) (by decide : 0<64)
      (show 0<2^(6*r+4) by positivity) cp
    rw [per]
    refine ⟨t,tp,fun y => ?_⟩
    change Ends (r+1) y ↔ _
    rw [ends_succ,←pre]
    exact ⟨fun ⟨u,e,rest⟩ => ⟨u,e,(old u).mp rest⟩,fun ⟨u,e,h⟩ => ⟨u,e,(old u).mpr h⟩⟩

/-- Number of dyadic bits fixed by the seven-step head, the six-step
quotients, and the four terminal bits. -/
def bits (k : ℕ) : ℕ := 8+6*(k+9)+4

/-- Exact cofactor class for all the natural-number witness equations. -/
theorem cofactor_class (k : ℕ) : ∃ r<2^bits k, ∀ w,
    (∃ y z, Witness k w y z) ↔ w ≡ r [MOD 2^bits k] := by
  obtain ⟨s,_,old⟩:=chain_class (k+9)
  have per : 2^bits k=256*2^(6*(k+9)+4) := by
    rw [show bits k=8+(6*(k+9)+4) by dsimp [bits];omega,pow_add];rfl
  have cp : (256*2^(6*(k+9)+4)).Coprime (81*3^(4*k)) := by
    rw [←per]
    exact (((by decide : Nat.Coprime 2 81).mul_right ((by decide : Nat.Coprime 2 3).pow_right _))).pow_left _
  obtain ⟨r,rp,pre⟩:=division_class (b:=43) (s:=s) (by decide : 0<256)
    (show 0<2^(6*(k+9)+4) by positivity) cp
  rw [per]
  refine ⟨r,rp,fun w => ?_⟩
  rw [←pre,Nat.mul_assoc 81]
  constructor
  · rintro ⟨y,z,h⟩
    exact ⟨y,h.head,(old y).mp ⟨z,h.chain,h.terminal⟩⟩
  · rintro ⟨y,eqn,cl⟩
    obtain ⟨z,chain,t⟩:=(old y).mpr cl
    exact ⟨y,z,eqn,chain,t⟩

/-- A placed cofactor with its original rank and separately chosen
ternary unit. -/
structure Located (B k w : ℕ) : Prop where
  unit : w%3=1
  above : B<8*(2^(4*k)*w)
  below : 4*(2^(4*k)*w) ≤ B
  witness : ∃ y z, Witness k w y z

theorem Located.margin {B k w : ℕ} (h : Located B k w) :
    B/8 < 2^(4*k)*w ∧ 2^(4*k)*w ≤ B/4 := by
  have a:=h.above
  have b:=h.below
  omega

private theorem room (k : ℕ) :
    8*(2^(4*k)*(3*2^(6*k+45+21)))*(2^k+1) ≤ 2^(11*k+110) := by
  have pos : 0<2^k := by positivity
  calc _ ≤ 8*(2^(4*k)*(3*2^(6*k+45+21)))*(2*2^k) := Nat.mul_le_mul_left _ (by omega)
       _ = 48*2^(11*k+66) := by
         rw [show 11*k+66=4*k+(6*k+45+21)+k by omega,
           pow_add (2:ℕ) (4*k+(6*k+45+21)) k,pow_add (2:ℕ) (4*k) (6*k+45+21)]
         ring
       _ ≤ 2^(11*k+110) := by
         rw [show 11*k+110=44+(11*k+66) by omega,pow_add (2:ℕ) 44]
         exact Nat.mul_le_mul_right _ (by decide)

/-- A strictly increasing sequence of representatives, with its first
2^k entries all inside the same original parent's physical price band. -/
theorem place_mono (B k : ℕ) (large : 2^(11*k+110) ≤ B) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i<2^k, Located B k (f i) := by
  obtain ⟨r,_,spec⟩:=cofactor_class k
  obtain ⟨f,inc,h⟩:=TowerClockPlacement.many B (4*k) (6*k+45) r (2^k) ((room k).trans large)
  refine ⟨f,inc,fun i hi => ?_⟩
  have found:=h i hi
  have eq : bits k=6*k+45+21 := by dsimp [bits];omega
  exact ⟨found.unit,found.above,found.below,(spec _).mpr (eq ▸ found.dyadic)⟩

/-- Exactly 2^k distinct cofactor witnesses can be selected at each
sufficiently large original parent B. -/
theorem place (B k : ℕ) (large : 2^(11*k+110) ≤ B) :
    ∃ s : Finset ℕ, s.card=2^k ∧ ∀ w∈s, Located B k w := by
  obtain ⟨f,inc,h⟩:=place_mono B k large
  refine ⟨(Finset.range (2^k)).image f,?_,?_⟩
  · rw [Finset.card_image_of_injective _ inc.injective,Finset.card_range]
  · intro w hw
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hw
    exact h i (Finset.mem_range.mp hi)

/-- A positive grade that moves with every parent B beyond the single
uniform threshold. -/
def grade (B : ℕ) : ℕ := (B.log2-110)/11

theorem diagonal (B : ℕ) (large : 2^121 ≤ B) :
    1 ≤ grade B ∧ ∃ s : Finset ℕ, s.card=2^grade B ∧ ∀ w∈s, Located B (grade B) w := by
  have nz : B≠0 := (lt_of_lt_of_le (by positivity : 0<(2:ℕ)^121) large).ne'
  have log:=(Nat.le_log2 nz).mpr large
  constructor
  · dsimp only [grade];omega
  · apply place
    apply (Nat.le_log2 nz).mp
    dsimp only [grade];omega

end CollatzConjecture.TowerDescentPlacement
