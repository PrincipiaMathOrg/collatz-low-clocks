import Collatz.Community.Ledger.TriplingSparseFirstContact
import Collatz.Community.Ledger.SparsePhysicalTernary

/-!
# Cofinal physical first-contact barriers in the original sparse set

The signed first-contact argument applies at arbitrarily large genuine
members, by fixing a primary dyadic depth and a ternary phase in the Mersenne
lifts. The result includes the same parent's lower arm as an endpoint.
The horizon here is on the original upper arm, before its three-step prefix.
-/

namespace CollatzConjecture.SparseCofinalClockBarrier
open Function TriplingSparseSignedPrefix TriplingSparseWitness

private theorem core {H k L w r : ℕ} (wp : 0 < w)
    (ternary : k=3^H*r) (dyadic : 17+243*k=2^L*w)
    (strong : 1024≤17+243*k) (large : 2*2^H < 17+243*k) :
    let B := 10+144*k
    let v := shortcutStep^[3] (9*B-1)
    (∀ y i g : ℕ, i≤ L → g≤ H → 6*y≤ B → shortcutStep^[i] v ≠ shortcutStep^[g] y) ∧
    (∀ c y i g : ℕ, 0 < c → c≤ B → c%9=1 → (y=c ∨ y=9*c-1) →
      i≤ L → g≤ H → shortcutStep^[i] v=shortcutStep^[g] y →
      c=B ∧ y=9*B-1 ∧ g=i+3) := by
  dsimp only
  let t := 17+243*k
  let B := 10+144*k
  have relationT : t=17+3^(H+5)*r := by
    dsimp [t]
    rw [ternary,pow_add]
    norm_num
    ring
  have tI : (t:ℤ)=17+3^(H+5)*(r:ℤ) := by exact_mod_cast relationT
  have parentI : (27*B:ℤ)=16*t-2 := by
    dsimp [B,t]
    omega
  have early : shortcutStep^[3] (9*B-1)=6*t-1 := by
    have e := shortcutIterate_add_pow 3 89 (162*k)
    rw [show 9*B-1=89+2^3*(162*k) by dsimp [B]; omega,e,
      show shortcutStep^[3] 89=101 by decide,show shortcutSlope 3 89=9 by decide]
    dsimp [t]
    omega
  have target (i g y : ℕ) (ih : i≤ L)
      (meet : shortcutStep^[i] (shortcutStep^[3] (9*B-1))=shortcutStep^[g] y) :
      (2:ℤ)^i*(step^[g] (y:ℤ)+1)=6*(t:ℤ)*3^i := by
    have tu : t=2^L*w := dyadic
    rw [early,show 6*t-1=2^L*(6*w)-1 by rw [tu]; ring_nf,
      tower_prefix _ _ _ ih (by omega)] at meet
    rw [cast_iter,←meet]
    have pos : 0<3^i*(2^(L-i)*(6*w)) := by positivity
    have eq : 2^i*(3^i*(2^(L-i)*(6*w))-1+1)=6*t*3^i := by
      rw [Nat.sub_add_cancel pos]
      calc
        _ = 6*(2^(i+(L-i))*w)*3^i := by rw [pow_add]; ring
        _ = _ := by rw [show i+(L-i)=L by omega,←tu]
    exact_mod_cast eq
  constructor
  · intro y i g ih gh cheap meet
    have h := signed_contact H i g gh B 0 t y r (by exact_mod_cast strong)
      (by exact_mod_cast large) tI parentI
      (Or.inl (by exact_mod_cast cheap)) (target i g y ih meet)
    dsimp [B] at h
    omega
  · intro c y i g cp cb adm endpoints ih gh meet
    have named : (y:ℤ)=c ∨ (y:ℤ)=9*c-1 := by
      rcases endpoints with h | h <;> omega
    have h := signed_contact H i g gh B c t y r (by exact_mod_cast strong)
      (by exact_mod_cast large) tI parentI
      (Or.inr ⟨by exact_mod_cast cb,by exact_mod_cast adm,named⟩) (target i g y ih meet)
    omega

/-- At fixed binary depth L, the physical upper arm can run through the
entire L-step window while the other endpoint is restricted to H steps. -/
theorem contact_at_parameters {H k L w r : ℕ}
    (depth : H+13≤ L) (wp : 0 < w)
    (phase : k=3^(H+3)*r) (dyadic : 17+243*k=2^L*w) :
    let B := 10+144*k
    (∀ y i g : ℕ, i≤ L → g≤ H → 6*y≤ B →
      shortcutStep^[i] (9*B-1) ≠ shortcutStep^[g] y) ∧
    (∀ c y i g : ℕ, 0 < c → c≤ B → c%9=1 → (y=c ∨ y=9*c-1) →
      i≤ L → g≤ H → shortcutStep^[i] (9*B-1)=shortcutStep^[g] y →
      c=B ∧ y=9*B-1 ∧ g=i) := by
  dsimp only
  let Q := H+3
  let B := 10+144*k
  have lb : 2^L≤17+243*k := by rw [dyadic]; exact Nat.le_mul_of_pos_right _ wp
  have mag : (2:ℕ)^(Q+10)=(2:ℕ)^Q*1024 := by rw [pow_add]; norm_num
  have qbound : (2:ℕ)^Q*1024 ≤ 2^L := by
    rw [←mag]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [Q]; omega)
  have pos : 0 < (2:ℕ)^Q := by positivity
  have h1 : 1024≤17+243*k := by omega
  have h2 : 2*2^Q < 17+243*k := by omega
  have contacts := core (H:=Q) wp phase dyadic h1 h2
  have move (y i g : ℕ)
      (meet : shortcutStep^[i] (9*B-1)=shortcutStep^[g] y) :
      shortcutStep^[i] (shortcutStep^[3] (9*B-1))=shortcutStep^[g+3] y := by
    rw [←iterate_add_apply, Nat.add_comm i 3, iterate_add_apply, meet,
      ←iterate_add_apply, Nat.add_comm 3 g]
  constructor
  · intro y i g ih gh price meet
    exact contacts.1 y i (g+3) ih (by dsimp [Q];omega) price (move y i g meet)
  · intro c y i g cp cb adm endpoints ih gh meet
    obtain ⟨cb',ye,time⟩ := contacts.2 c y i (g+3) cp cb adm endpoints
      ih (by dsimp [Q];omega) (move y i g meet)
    exact ⟨cb',ye,by omega⟩

/-- Beyond every numerical bound, actual S contains a parent whose physical
upper orbit has no short contact with a paid integer, earlier admitted
parent's two arms, or its own lower arm. -/
theorem cofinal_first_contact (H N : ℕ) :
    ∃ B>N, TriplingMersenneSupport.S B ∧
      (∀ y i g : ℕ, i≤ H → g≤ H → 6*y≤ B →
        shortcutStep^[i] (9*B-1) ≠ shortcutStep^[g] y) ∧
      (∀ c y i g : ℕ, 0 < c → c≤ B → c%9=1 → (y=c ∨ y=9*c-1) →
        i≤ H → g≤ H → shortcutStep^[i] (9*B-1)=shortcutStep^[g] y →
        c=B ∧ y=9*B-1 ∧ g=i) := by
  let L := H+13
  obtain ⟨k,w,e,kN,wp,_,_,dy,_,address,live⟩ :=
    SparsePhysicalTernary.parameter_class L (H+3) 0 N
  obtain ⟨r,phase⟩ := Nat.modEq_zero_iff_dvd.mp address
  have contacts := contact_at_parameters (H:=H) (k:=k) (L:=L) (w:=w) (r:=r) (by rfl) wp phase (by simpa only [Nat.add_comm] using dy)
  refine ⟨10+144*k,by omega,live,?_,?_⟩
  · intro y i g ih gh price
    exact contacts.1 y i g (by dsimp [L]; omega) gh price
  · intro c y i g cp cb adm endpoints ih gh meet
    exact contacts.2 c y i g cp cb adm endpoints (by dsimp [L]; omega) gh meet


private theorem main_source_survives {k L w : ℕ} (wp : 0 < w)
    (dyadic : 17+243*k=2^L*w) (reserve : 2^L*(2*w)≤3^L) :
    let n := 39+576*k
    ∀ j ≤ n.size, n ≤ shortcutStep^[j] n := by
  let n := 39+576*k
  change ∀ j ≤ n.size, n ≤ shortcutStep^[j] n
  have n4 : shortcutStep^[4] n=2^L*(4*w)-1 := by
    have eq := shortcutIterate_add_pow 4 39 (36*k)
    have f : n=39+2^4*(36*k) := by dsimp [n]; ring
    rw [f,eq,show shortcutStep^[4] 39=67 by decide,show shortcutSlope 4 39=27 by decide]
    rw [show 2^L*(4*w)=4*(17+243*k) by rw [dyadic];ring]
    omega
  have strict : n < 2^L*(4*w) := by
    rw [show 2^L*(4*w)=4*(17+243*k) by rw [dyadic];ring]
    dsimp [n]
    omega
  have size : n.size ≤ L+w.size+2 := by
    apply Nat.size_le.mpr
    calc
      n < 2^L*(4*w) := strict
      _ < 2^L*(4*2^w.size) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self w) (by decide))
          (by positivity)
      _ = (2:ℕ)^(L+w.size+2) := by rw [pow_add,pow_add]; norm_num; ring
  intro j hj
  by_cases first : j<4
  · have early (m : ℕ) (hm : m ≤ 3) : n ≤ shortcutStep^[m] n := by
      have form : n=2^3*(5+72*k)-1 := by dsimp [n]; omega
      rw [form,tower_prefix m 3 _ hm (by omega)]
      have cmp := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) m
      have le := Nat.mul_le_mul_right (2^(3-m)*(5+72*k)) cmp
      rw [←mul_assoc,←pow_add,show m+(3-m)=3 by omega] at le
      omega
    exact early j (by omega)
  let a:=j-4
  have ja : j=a+4 := by dsimp [a];omega
  rw [ja,iterate_add_apply,n4]
  by_cases middle : a≤ L
  · rw [tower_prefix _ _ _ middle (by omega)]
    have cmp := Nat.mul_le_mul_right (2^(L-a)*(4*w))
      (Nat.pow_le_pow_left (show 2≤3 by decide) a)
    rw [←mul_assoc,←pow_add,show a+(L-a)=L by omega] at cmp
    omega
  let d:=a-L
  have ad : a=d+L := by dsimp [d];omega
  rw [ad,iterate_add_apply,tower _ _ (by omega)]
  have tail : d≤ w.size := by dsimp [d,a];omega
  have wsp : 0 < w.size := Nat.size_pos.mpr wp
  have hp : (2:ℕ)^(w.size-1)≤ w := Nat.lt_size.mp (by omega)
  have wu : (2:ℕ)^w.size≤2*w := by
    conv_lhs => rw [show w.size=(w.size-1)+1 by omega,pow_succ]
    omega
  have td : (2:ℕ)^d≤2*w := (Nat.pow_le_pow_right (by decide) tail).trans wu
  have g : (2:ℕ)^d * 2^L≤3^L := by
    calc
      _ = 2^L*2^d := Nat.mul_comm _ _
      _ ≤ 2^L*(2*w) := Nat.mul_le_mul_left _ td
      _ ≤ _ := reserve
  have gs := Nat.mul_le_mul_right (4*w) g
  rw [mul_assoc] at gs
  have loss := half_bound d (3^L*(4*w)-1)
  have target : 2^d*n<2^d*(2^L*(4*w)) := Nat.mul_lt_mul_of_pos_left strict (by positivity)
  have scaled : 2^d*n ≤ 2^d*shortcutStep^[d] (3^L*(4*w)-1) := by omega
  exact Nat.le_of_mul_le_mul_left scaled (by positivity)

private theorem no_drop_of_bound (n : ℕ) :
    ∀ (f x : ℕ), (∀ j ≤ f, n ≤ shortcutStep^[j] x) → TriplingOneFamilySparseRequests.drops n f x=false
  | 0, x, h => by
    have hh := h 0 le_rfl
    change n≤ x at hh
    simp [TriplingOneFamilySparseRequests.drops,not_lt_of_ge hh]
  | f+1, x, h => by
    have hh := h 0 (by omega)
    change n≤ x at hh
    have next (j : ℕ) (hj : j≤ f) : n≤ shortcutStep^[j] (shortcutStep x) := by
      rw [← iterate_succ_apply]
      exact h (j+1) (by omega)
    simp [TriplingOneFamilySparseRequests.drops,not_lt_of_ge hh,no_drop_of_bound n f _ next]

/-- A whole reserve of odd tails at each depth survives the literal paper
source horizon. This allows counts of simultaneous contact obstructions
without requiring the Mersenne lifting subfamily. -/
theorem sparse_of_odd_run_reserve {k L w : ℕ} (kp : 0 < k) (wp : 0 < w)
    (dyadic : 17+243*k=2^L*w) (reserve : 2^L*(2*w)≤3^L) :
    TriplingMersenneSupport.S (10+144*k) := by
  let r : TriplingOneFamilySparseRequests.RequestRay := ⟨615,576,154,144⟩
  have rm : r∈TriplingMersenneSupport.paperRequests := by
    apply List.mem_append_left
    exact List.mem_cons_self
  have par : TriplingOneFamilySparseRequests.parent r (k-1)=10+144*k := by
    change 154+144*(k-1)=10+144*k
    omega
  have src : TriplingOneFamilySparseRequests.source r (k-1)=39+576*k := by
    change 615+576*(k-1)=39+576*k
    omega
  rw [←par]
  apply TriplingOneFamilySparseRequests.sparse_of_request rm (by decide)
  · rw [par]
    omega
  · rw [src]
    exact no_drop_of_bound _ _ _ (main_source_survives wp dyadic reserve)

/-- No constant simultaneous clock bound can certify all direct physical
meetings on the actual S, even after removing a finite initial segment. -/
theorem cofinal_no_short_meet (H N : ℕ) :
    ∃ B>N, TriplingMersenneSupport.S B ∧
      ∀ i j : ℕ, i≤ H → j≤ H → shortcutStep^[i] (9*B-1) ≠ shortcutStep^[j] B := by
  obtain ⟨B,big,live,_,contact⟩ := cofinal_first_contact H N
  have bp : 0 < B := by omega
  have prof : B%144=10 := TriplingOneFamilySparseRequests.sparse_profile live
  refine ⟨B,big,live,?_⟩
  intro i j ih jh e
  have q := contact B B i j bp le_rfl (by omega) (Or.inl rfl) ih jh e
  omega

#print axioms cofinal_first_contact
#print axioms cofinal_no_short_meet

end CollatzConjecture.SparseCofinalClockBarrier
