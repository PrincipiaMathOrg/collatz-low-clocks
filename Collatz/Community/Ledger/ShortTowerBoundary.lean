import Collatz.Community.Ledger.ShortSevenTowerChart
import Collatz.Community.Ledger.PhysicalBinaryRank

/-!
# Seven-step tower meetings at the physical sparse boundary

At the boundary index `u = 5+72k`, the relevant crest is `9u`.
One terminal phase gives an ordinary first meeting of both canonical
tower comparisons. Without a phase test, each `k = 8+32a` transports
the named binary edge to the strictly cheaper index `184+729a`.
-/

namespace CollatzConjecture.ShortTowerBoundary

open Function
open TriplingProfile214ThickOriginalS (T)
open ShortSevenTowerChart (relay_values direct)
open TowerClockChart (Both)
open PhysicalBinaryWindow (Edge)
open TriplingOneFamilySparseRequests (Q)

private theorem transport {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (T n))
    {i x y : ℕ} (move : T^[i] x=y) : P x ↔ P y :=
  move ▸ OneFamilyChainEndToEnd.label_iterate inv i x

/-- The reverse order at clock n+7 gives a new canonical tower of
grade n−1, independently of the phase and of the parity of v. -/
theorem tower_relay {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (T n))
    {c n v : ℕ} (pos : 1≤n) (vp : 0<v) (eqn : 9*c+43=2^(n+7)*v) :
    (P (c-1) ↔ P (3*c-1)) ↔ PhysicalBinaryRank.Tower P (n-1) v := by
  obtain ⟨low,adj,_⟩ := relay_values vp eqn
  rw [transport inv low,transport inv adj,PhysicalBinaryRank.Tower,
    show n-1+2=n+1 by omega,show n-1+3=n+2 by omega]
  exact iff_comm

/-- The exact arithmetic phase on the physical parameter k. -/
def Phase (k n : ℕ) : Prop :=
  ∃ v, 0<v ∧ 56+729*k=2^(n+4)*v ∧ 3*3^n*v%4=3

theorem entrance_at_boundary (k : ℕ) : (9*(5+72*k))%128=109 ↔ k%16=8 := by omega

/-- The odd cofactor is automatically a ternary unit throughout the
entrance progression. Positive extra height is exactly k=8 modulo 32. -/
theorem boundary_height {k : ℕ} (entrance : k%16=8) :
    ∃ n v, 0<v ∧ Odd v ∧ v%3≠0 ∧ 56+729*k=2^(n+4)*v ∧ (1≤n ↔ k%32=8) := by
  let f := (56+729*k)/16
  have mf : 56+729*k=16*f := by dsimp [f]; omega
  obtain ⟨n,v,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : f≠0)
  have mass : 56+729*k=2^(n+4)*v := by rw [mf,fac,pow_add]; ring
  have pos : 0<v := by obtain ⟨a,eq⟩ := odd; omega
  have unit : v%3≠0 := by
    intro bad
    have dvd : 3 ∣ 56+729*k := mass ▸
      (Nat.dvd_of_mod_eq_zero bad).trans (dvd_mul_left v (2^(n+4)))
    have zero := Nat.mod_eq_zero_of_dvd dvd
    omega
  refine ⟨n,v,pos,odd,unit,mass,?_⟩
  constructor
  · intro hn
    have dvd : 32 ∣ 56+729*k := mass ▸
      (show (2:ℕ)^5 ∣ 2^(n+4) from pow_dvd_pow 2 (by omega)).trans (dvd_mul_right _ _)
    have div := Nat.mod_eq_zero_of_dvd dvd
    omega
  · intro hk
    by_contra! hn
    have zero : n=0 := by omega
    subst n
    norm_num at mass
    obtain ⟨a,eq⟩ := odd
    omega

private theorem boundary_eq {k n v : ℕ} (eqn : 56+729*k=2^(n+4)*v) :
    9*(9*(5+72*k))+43=2^(n+7)*v := by
  rw [show n+7=3+(n+4) by omega,pow_add,Nat.mul_assoc,←eqn]
  omega

theorem relay_price {k n v : ℕ} (height : 1≤n) (eqn : 56+729*k=2^(n+4)*v) :
    let u := 5+72*k
    let r := 2^(n-1)*v
    r=(81*u+43)/256 ∧ 0<r ∧ r<u := by
  have mass := boundary_eq eqn
  rw [show n+7=8+(n-1) by omega,pow_add,
    show 2^8*2^(n-1)*v=256*(2^(n-1)*v) by ring] at mass
  dsimp only
  omega

theorem named_meeting {k n v : ℕ} (vp : 0<v) (eqn : 56+729*k=2^(n+4)*v)
    (phase : 3*3^n*v%4=3) :
    Both (9*(5+72*k)) (n+9) ((9*3^n*v-1)/4) :=
  direct vp (boundary_eq eqn) phase

private theorem edge_at {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (T n)) {u : ℕ} (up : 0<u) :
    Edge P u ↔ (P (9*u-1) ↔ P (27*u-1)) :=
  PhysicalBinaryRank.edge_iff_tower (P:=P) inv (s:=0) up (by simp)

theorem named_edge {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (T n)) {k n : ℕ}
    (h : Phase k n) : Edge P (5+72*k) := by
  obtain ⟨v,vp,eqn,phase⟩ := h
  have hit := named_meeting vp eqn phase
  apply (edge_at inv (by omega)).mpr
  have eq : 3*(9*(5+72*k))=27*(5+72*k) := by ring
  exact (transport inv hit.adjacent.lower).trans (eq ▸ (transport inv hit.adjacent.upper).symm)

private theorem callback_of_edge {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (T n)) {k : ℕ}
    (smaller : SparseBinaryDiagonal.Earlier P (5+72*k)) (edge : Edge P (5+72*k)) :
    Q P (10+144*k) := by
  rw [show 10+144*k=2*(5+72*k) by omega]
  exact (PhysicalBinaryRank.physical_substitution inv (by omega) smaller).mpr edge

theorem named_callback {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (T n)) {k n : ℕ}
    (h : Phase k n) (smaller : SparseBinaryDiagonal.Earlier P (5+72*k)) :
    Q P (10+144*k) := callback_of_edge inv smaller (named_edge inv h)

/-- On the direct branch, the original parent callback is exactly its
transverse comparison. The transverse address is 2 modulo 9. -/
theorem pending_callback {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (T n)) {k n : ℕ}
    (h : Phase k n) : (Q P (10+144*k) ↔ Q P (2+27*k)) ∧ (2+27*k)%9=2 := by
  have edge := named_edge inv h
  have tri := SparsePhysicalBinary.comparison_triangle inv k
  change Q P (2+27*k) ↔ (Q P (10+144*k) ↔ Edge P (5+72*k)) at tri
  exact ⟨⟨fun cb => tri.mpr ⟨fun _ => edge,fun _ => cb⟩,fun tr => (tri.mp tr).mpr edge⟩,by omega⟩

/-- All k in this progression exchange their boundary edge for one
strictly cheaper specified edge, including the failed terminal phases.
Its doubled index is outside the residue of the original Below callbacks. -/
theorem boundary_relay {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (T n)) {k : ℕ} (addr : k%32=8) :
    let u := 5+72*k
    let r := (81*u+43)/256
    r=184+729*(k/32) ∧ 0<r ∧ r<u ∧ (2*r)%9=8 ∧
      (Edge P u ↔ Edge P r) := by
  dsimp only
  let u := 5+72*k
  let r := (81*u+43)/256
  have spec : r=184+729*(k/32) := by dsimp [u,r]; omega
  have pos : 0<r := by omega
  have mass : 9*(9*u)+43=2^(1+7)*r := by dsimp [u,r]; omega
  have tr := tower_relay inv (by decide : 1≤1) pos mass
  change (P (9*u-1) ↔ P (3*(9*u)-1)) ↔ (P (9*r-1) ↔ P (27*r-1)) at tr
  rw [show 3*(9*u)=27*u by ring] at tr
  refine ⟨spec,pos,?_,by omega,(edge_at inv (u:=u) (by dsimp [u];omega)).trans
    (tr.trans (edge_at inv pos).symm)⟩
  omega

/-- The original transverse comparison identifies the remaining
physical callback with the smaller edge in the seven-step relay. -/
theorem relay_triangle {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (T n)) {k : ℕ} (addr : k%32=8) :
    Q P (2+27*k) ↔ (Q P (10+144*k) ↔ Edge P ((81*(5+72*k)+43)/256)) := by
  obtain ⟨_,_,_,_,relay⟩ := boundary_relay inv addr
  have tri := SparsePhysicalBinary.comparison_triangle inv k
  change Q P (2+27*k) ↔ (Q P (10+144*k) ↔ Edge P (5+72*k)) at tri
  rwa [relay] at tri

def Selected (k : ℕ) : Prop := k%32=8 ∨ k%64=24

theorem phase_zero (k : ℕ) : Phase k 0 ↔ k%64=24 := by
  constructor
  · rintro ⟨v,_,mass,phase⟩
    have ph : 3*v ≡ 3*1 [MOD 4] := by
      change 3*v%4=3
      simpa only [pow_zero,Nat.mul_one] using phase
    have v1 := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 4 3) ph
    have addr : 56+729*k ≡ 56+729*24 [MOD 64] := by
      rw [mass]
      exact (v1.mul_left' 16).trans (by decide)
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.Coprime 64 729)
      (Nat.ModEq.add_left_cancel' 56 addr)
  · intro cut
    refine ⟨1097+2916*(k/64),by omega,?_,?_⟩ <;> norm_num <;> omega

theorem selected_iff (k : ℕ) : Selected k ↔ k%64=8 ∨ k%64=24 ∨ k%64=40 := by
  unfold Selected
  omega

theorem selected_exact (k : ℕ) : Selected k ↔ k%32=8 ∨ ∃ n, Phase k n := by
  constructor
  · rintro (addr|addr)
    · exact Or.inl addr
    · exact Or.inr ⟨0,(phase_zero k).mpr addr⟩
  · rintro (addr|⟨n,phase⟩)
    · exact Or.inl addr
    · cases n with
      | zero => exact Or.inr ((phase_zero k).mp phase)
      | succ n =>
        obtain ⟨v,_,mass,_⟩ := phase
        have div : 32 ∣ 56+729*k := mass ▸
          (show (2:ℕ)^5 ∣ 2^(n+1+4) from pow_dvd_pow 2 (by omega)).trans (dvd_mul_right _ _)
        have rem := Nat.mod_eq_zero_of_dvd div
        exact Or.inl (by omega)

theorem selected_callback {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (T n)) {k : ℕ}
    (h : Selected k) (smaller : SparseBinaryDiagonal.Earlier P (5+72*k)) :
    Q P (10+144*k) := by
  rcases h with cut|cut
  · obtain ⟨_,pos,cost,_,relay⟩ := boundary_relay inv cut
    exact callback_of_edge inv smaller (relay.mpr (smaller _ pos cost))
  · exact named_callback inv ((phase_zero k).mpr cut) smaller

theorem selected_count (a : ℕ) :
    (Finset.univ.filter (fun j : Fin 64 =>
      (64*a+j.val)%32=8 ∨ (64*a+j.val)%64=24)).card=3 := by
  have eq (j : Fin 64) : ((64*a+j.val)%32=8 ∨ (64*a+j.val)%64=24) ↔
      (j.val%32=8 ∨ j.val%64=24) := by omega
  simp only [eq]
  decide +kernel

/-- With the original sparse Below at the physical parent, any failed
callback on the selected classes forces a strictly smaller first binary
failure. Its doubled index is outside original S and its upper endpoint
exceeds the original paid interval. -/
theorem ranked_failure {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (T n)) {k : ℕ}
    (pick : Selected k) (site : TriplingMersenneSupport.S (10+144*k))
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10+144*k))
    (fail : ¬Q P (10+144*k)) :
    TriplingFullHorizonResidual.Residual4 (10+144*k) ∧
      ∃ r, PhysicalBinaryRank.FirstEdge P r ∧ 2*r<10+144*k ∧
        10+144*k<196609*(8*r-1) ∧ ¬TriplingMersenneSupport.S (2*r) := by
  classical
  have bad : ∃ r, 0<r ∧ r<5+72*k ∧ ¬Edge P r := by
    by_contra! all
    exact fail (selected_callback inv pick all)
  let r := Nat.find bad
  obtain ⟨pos,smaller,miss⟩ := Nat.find_spec bad
  have first : PhysicalBinaryRank.FirstEdge P r := by
    refine ⟨pos,miss,?_⟩
    intro v vp vr
    by_contra off
    exact Nat.find_min bad vr ⟨vp,vr.trans smaller,off⟩
  obtain ⟨C,⟨Cpos,Clive,Cfail,Cprior⟩,residual,_,cap,diagonal⟩ :=
    PhysicalBinaryRank.first_failure_bracket inv first
  have identify : C=10+144*k := by
    rcases lt_trichotomy C (10+144*k) with early|same|late
    · have Vc : OneFamilyChainEndToEnd.V C=C := TriplingOneFamilySparseRequests.rank_at_sparse Clive
      have Vb : OneFamilyChainEndToEnd.V (10+144*k)=10+144*k :=
        TriplingOneFamilySparseRequests.rank_at_sparse site
      obtain ⟨_,_,_,_,_,profile,_⟩ := TriplingOneFamilySparseRequests.sparse_iff.mp Clive
      exact (Cfail (below _ Cpos (by omega) (by rwa [Vc,Vb]))).elim
    · exact same
    · exact (fail (Cprior _ (by omega) site late)).elim
  subst C
  have strict : 2*r<10+144*k := by dsimp only [r]; omega
  exact ⟨residual,r,first,strict,cap,fun live => (Nat.ne_of_lt strict) (diagonal.mpr live).symm⟩

private theorem phase_value (n v : ℕ) : 3*3^n*v%4=3 ↔ v ≡ 3^n [MOD 4] := by
  have square : 3^n*3^n ≡ 1 [MOD 4] := by
    simpa only [mul_pow,one_pow] using (show (3:ℕ)*3 ≡ 1 [MOD 4] by decide).pow n
  have base : 3*3^n*3^n ≡ 3 [MOD 4] := by
    simpa only [Nat.mul_assoc,Nat.mul_one] using square.mul_left 3
  have cp : Nat.Coprime 4 (3*3^n) := by
    rw [show 3*3^n=3^(n+1) by ring]
    exact (by decide : Nat.Coprime 4 3).pow_right _
  constructor
  · intro h
    have hm : 3*3^n*v ≡ 3 [MOD 4] := h
    exact Nat.ModEq.cancel_left_of_coprime cp (hm.trans base.symm)
  · intro h
    exact (h.mul_left (3*3^n)).trans base

private theorem phase_mod (k n : ℕ) : Phase k n ↔
    56+729*k ≡ 2^(n+4)*3^n [MOD 2^(n+6)] := by
  rw [show 2^(n+6)=2^(n+4)*4 by
    rw [show n+6=n+4+2 by omega,pow_add]; rfl]
  constructor
  · rintro ⟨v,_,eqn,phase⟩
    rw [eqn]
    exact ((phase_value n v).mp phase).mul_left' _
  · intro h
    have dvd : 2^(n+4) ∣ 56+729*k := Nat.modEq_zero_iff_dvd.mp
      ((h.of_dvd (dvd_mul_right _ 4)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ (3^n))))
    obtain ⟨v,eqn⟩ := dvd
    have pos : 0<v := by
      by_contra! hv
      have zv : v=0 := by omega
      simp [zv] at eqn
    rw [eqn] at h
    exact ⟨v,pos,eqn,(phase_value n v).mpr (Nat.ModEq.mul_left_cancel' (by positivity) h)⟩

/-- For each additional clock exactly one physical index class closes
directly, modulo 2^(n+6). -/
theorem phase_class (n : ℕ) : ∃ r : Fin (2^(n+6)), ∀ k,
    Phase k n ↔ k ≡ r.val [MOD 2^(n+6)] := by
  let M := (2:ℕ)^(n+6)
  let t := 2^(n+4)*3^n
  have cp : Nat.Coprime 729 M := (by decide : Nat.Coprime 729 2).pow_right _
  let z := Nat.chineseRemainder cp 56 t
  have hz : z.val%729=56 := z.prop.1
  have form : 56+729*(z.val/729)=z.val := by omega
  have zbound := Nat.chineseRemainder_lt_mul cp 56 t (by decide) (by dsimp [M];positivity)
  have small : z.val/729<M := (Nat.div_lt_iff_lt_mul (by decide)).mpr
    (zbound.trans_eq (Nat.mul_comm 729 M))
  have base : 56+729*(z.val/729) ≡ t [MOD M] := by rw [form]; exact z.prop.2
  refine ⟨⟨_,small⟩,?_⟩
  intro k
  rw [phase_mod]
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime cp.symm
      (Nat.ModEq.add_left_cancel' 56 (h.trans base.symm))
  · intro h
    exact ((h.mul_left 729).add_left 56).trans base

theorem phase_unique {k n m : ℕ} (hn : Phase k n) (hm : Phase k m) : n=m := by
  have bound {a b : ℕ} (src : Phase k a) (dst : Phase k b) : ¬a<b := by
    rintro lt
    obtain ⟨v,_,mass,phase⟩ := src
    obtain ⟨w,_,mass',_⟩ := dst
    have odd : Odd v := (Nat.odd_mul.mp (Nat.odd_iff.mpr (by omega : 3*3^a*v%2=1))).2
    have level : 2^((a+4)+1) ∣ 56+729*k := mass' ▸
      (pow_dvd_pow (2:ℕ) (by omega : (a+4)+1≤b+4)).trans (dvd_mul_right _ _)
    rw [mass,pow_succ] at level
    have two : 2 ∣ v := Nat.dvd_of_mul_dvd_mul_left (by positivity) level
    have even := Nat.mod_eq_zero_of_dvd two
    have parity := Nat.odd_iff.mp odd
    omega
  exact le_antisymm (Nat.le_of_not_gt (bound hm hn)) (Nat.le_of_not_gt (bound hn hm))

/-- All omitted heights n≥H lie in a single residue class modulo
2^(H+4). Together with the disjoint exact phase counts this bounds
the full tail when passing from finite clock counts to density. -/
theorem tail_class (H : ℕ) : ∃ r : Fin (2^(H+4)), ∀ k n, H≤n → Phase k n →
    k ≡ r.val [MOD 2^(H+4)] := by
  have high {k n : ℕ} (hn : H≤n) (phase : Phase k n) :
      56+729*k ≡ 0 [MOD 2^(H+4)] := by
    obtain ⟨v,_,mass,_⟩ := phase
    rw [mass]
    exact Nat.modEq_zero_iff_dvd.mpr
      ((pow_dvd_pow 2 (by omega : H+4≤n+4)).trans (dvd_mul_right _ _))
  obtain ⟨q,spec⟩ := phase_class H
  have atq := high le_rfl ((spec q.val).mpr (Nat.ModEq.refl _))
  let M := (2:ℕ)^(H+4)
  have cp : Nat.Coprime M 729 := (by decide : Nat.Coprime 2 729).pow_left _
  refine ⟨⟨q.val%M,Nat.mod_lt _ (by dsimp [M];positivity)⟩,?_⟩
  intro k n hn phase
  have eq := Nat.ModEq.add_left_cancel' 56 ((high hn phase).trans atq.symm)
  exact (Nat.ModEq.cancel_left_of_coprime cp eq).trans (Nat.mod_modEq _ _).symm

open Classical in
theorem phase_count (n a : ℕ) :
    (Finset.univ.filter (fun j : Fin (2^(n+6)) => Phase (2^(n+6)*a+j.val) n)).card=1 := by
  obtain ⟨r,cl⟩ := phase_class n
  have eq : (Finset.univ.filter (fun j : Fin (2^(n+6)) =>
      Phase (2^(n+6)*a+j.val) n))={r} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton,cl]
    have off : 2^(n+6)*a+j.val ≡ j.val [MOD 2^(n+6)] := Nat.ModEq.modulus_mul_add
    constructor
    · intro h
      have same := off.symm.trans h
      change j.val%2^(n+6)=r.val%2^(n+6) at same
      exact Fin.ext (by simpa only [Nat.mod_eq_of_lt j.isLt,Nat.mod_eq_of_lt r.isLt] using same)
    · rintro rfl
      exact off
  rw [eq,Finset.card_singleton]

#print axioms boundary_relay
#print axioms selected_callback
#print axioms ranked_failure
#print axioms phase_count

end CollatzConjecture.ShortTowerBoundary
