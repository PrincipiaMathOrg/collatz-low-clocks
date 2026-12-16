import Collatz.Community.Ledger.HardSquareReceiptFamily

/-! Lower bounds for every bounded ordinary source-wallet path. Each displayed affine cut
    is closed under both orientations of every ordinary edge strictly below the proposed cap. -/
namespace CollatzConjecture.HardSquareCheapThreshold
open Function TriplingOrbitComponentResidual
open HardSquareReceiptFamily (origin parentAt)

private theorem cut_bound {n C M H : ℕ} {cut : ℕ → Prop} (hi : cut (upper C))
    (least : ∀ x, cut x → n≤ x) (low : C<n)
    (closed : ∀ x y, x<H → y<H → shortcutStep x=y → (cut x ↔ cut y))
    (yes : SourceWalletOrbit.Accept n C M) : H≤ M := by
  by_contra failed
  have cap : M<H := by omega
  have inv {a b : Fin M} (path : (ordinaryGraph M).Reachable a b) : cut (value a) ↔ cut (value b) := by
    obtain ⟨w⟩ := path
    induction w with
    | nil => exact Iff.rfl
    | cons e _ ih =>
      rcases e.2 with f|back
      · exact (closed _ _ ((value_le _).trans_lt cap) ((value_le _).trans_lt cap) f).trans ih
      · exact (closed _ _ ((value_le _).trans_lt cap) ((value_le _).trans_lt cap) back).symm.trans ih
  obtain ⟨a,b,l,r,arms⟩ := yes
  have inside : cut (value b) := r ▸ hi
  rcases arms with meet | ⟨_,z,small,toZ⟩
  · have h := least _ ((inv meet).mpr inside)
    omega
  · exact (not_le_of_gt small) (least _ ((inv toZ).mp inside))

set_option maxHeartbeats 2000000

abbrev sixHeight (t : ℕ) := 6426728+6377292*t

private def sixCut (t x : ℕ) : Prop :=
  x=2538953+2519424*t ∨
  x=3808430+3779136*t ∨
  x=5077906+5038848*t ∨
  x=1692635+1679616*t ∨
  x=1904215+1889568*t ∨
  x=3385270+3359232*t ∨
  x=1128423+1119744*t ∨
  x=2856323+2834352*t ∨
  x=2256846+2239488*t ∨
  x=4284485+4251528*t ∨
  x=5712646+5668704*t ∨
  x=4513692+4478976*t

private theorem six_least {t x : ℕ} (inside : sixCut t x) : 1128423+1119744*t≤ x := by
  rcases inside with h | h | h | h | h | h | h | h | h | h | h | h <;> omega

private theorem six_arcs {t x y : ℕ} (lx : x<sixHeight t) (ly : y<sixHeight t)
    (edge : shortcutStep x=y) : sixCut t x ↔ sixCut t y := by
  change x<6426728+6377292*t at lx
  change y<6426728+6377292*t at ly
  unfold sixCut
  constructor
  · intro which
    rcases which with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at edge lx
    · rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)] at edge
      exact Or.inr (Or.inl (by omega))
    · rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)] at edge
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)] at edge
      exact Or.inl (by omega)
    · rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)] at edge
      exact Or.inl (by omega)
    · rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)] at edge
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    · rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)] at edge
      exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)] at edge
      exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)] at edge
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
    · rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)] at edge
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    · rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)] at edge
      omega
    · rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)] at edge
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    · rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)] at edge
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
  · intro which
    rcases which with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at edge ly
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · omega
      · exact Or.inl (by omega)
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · omega
      · omega
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · exact Or.inr (Or.inl (by omega))
      · omega
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · omega
      · omega
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))
      · omega
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega))))))))))))
      · omega
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · omega
      · omega
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · omega
      · omega

/-- Every source-wallet path on this phase needs at least the indicated peak, independent of its clocks. -/
theorem six_necessary (t M : ℕ)
    (yes : SourceWalletOrbit.Accept (origin (6+8*t)) (parentAt (6+8*t)) M) : sixHeight t≤ M := by
  apply cut_bound (cut:=sixCut t) _ _ _ (fun x y => six_arcs) yes
  · apply Or.inl
    unfold upper parentAt
    omega
  · intro x mem
    have h := six_least mem
    change 288615+139968*(6+8*t)≤ x
    omega
  · unfold parentAt origin
    omega

abbrev oneHeight (t : ℕ) := 1627280+2125764*t

private def oneCut (t x : ℕ) : Prop :=
  x=964313+1259712*t ∨
  x=1446470+1889568*t ∨
  x=642875+839808*t ∨
  x=723235+944784*t ∨
  x=1285750+1679616*t ∨
  x=428583+559872*t ∨
  x=1084853+1417176*t ∨
  x=857166+1119744*t

private theorem one_least {t x : ℕ} (inside : oneCut t x) : 428583+559872*t≤ x := by
  rcases inside with h | h | h | h | h | h | h | h <;> omega

private theorem one_arcs {t x y : ℕ} (lx : x<oneHeight t) (ly : y<oneHeight t)
    (edge : shortcutStep x=y) : oneCut t x ↔ oneCut t y := by
  change x<1627280+2125764*t at lx
  change y<1627280+2125764*t at ly
  unfold oneCut
  constructor
  · intro which
    rcases which with h | h | h | h | h | h | h | h <;> rw [h] at edge lx
    · rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)] at edge
      exact Or.inr (Or.inl (by omega))
    · rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)] at edge
      exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)] at edge
      exact Or.inl (by omega)
    · rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)] at edge
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))))
    · rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)] at edge
      exact Or.inr (Or.inr (Or.inl (by omega)))
    · rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)] at edge
      exact Or.inr (Or.inr (Or.inl (by omega)))
    · rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)] at edge
      omega
    · rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)] at edge
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
  · intro which
    rcases which with h | h | h | h | h | h | h | h <;> rw [h] at edge ly
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · omega
      · exact Or.inr (Or.inr (Or.inl (by omega)))
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · omega
      · exact Or.inl (by omega)
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · exact Or.inr (Or.inl (by omega))
      · omega
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · omega
      · omega
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((by omega))))))))
      · omega
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · rw [shortcutStep] at edge
      split at edge <;> rename_i parity <;> rw [Nat.even_iff] at parity
      · omega
      · omega

/-- Every source-wallet path on this phase needs at least the indicated peak, independent of its clocks. -/
theorem one_necessary (t M : ℕ)
    (yes : SourceWalletOrbit.Accept (origin (1+4*t)) (parentAt (1+4*t)) M) : oneHeight t≤ M := by
  apply cut_bound (cut:=oneCut t) _ _ _ (fun x y => one_arcs) yes
  · apply Or.inl
    unfold upper parentAt
    omega
  · intro x mem
    have h := one_least mem
    change 288615+139968*(1+4*t)≤ x
    omega
  · unfold parentAt origin
    omega
/-- Lift the actual two ordinary paths and their smaller endpoint certificates into a larger band. -/
theorem accept_mono {n C L M : ℕ} (cap : L≤ M) (yes : SourceWalletOrbit.Accept n C L) :
    SourceWalletOrbit.Accept n C M := by
  let lift (x : Fin L) : Fin M := ⟨x.val,x.isLt.trans_le cap⟩
  have path {a b : Fin L} (p : (ordinaryGraph L).Reachable a b) : (ordinaryGraph M).Reachable (lift a) (lift b) := by
    apply map_reachable lift (G:=ordinaryGraph L) _ p
    intro x y edge
    rcases edge.2 with f|back
    · exact reaches_edge (show Ordinary (lift x) (lift y) from f)
    · exact (reaches_edge (show Ordinary (lift y) (lift x) from back)).symm
  have payment {a : Fin L} (h : SourceWalletOrbit.Paid n a) : SourceWalletOrbit.Paid n (lift a) := by
    obtain ⟨z,small,walk⟩ := h
    exact ⟨lift z,small,path walk⟩
  obtain ⟨a,b,low,high,how⟩ := yes
  exact ⟨lift a,lift b,low,high,how.elim (fun p => Or.inl (path p))
    (fun fees => Or.inr ⟨payment fees.1,payment fees.2⟩)⟩

private theorem one_upper_clock (t : ℕ) : shortcutStep^[6] (upper (parentAt (1+4*t)))=406820+531441*t := by
  have inForm : upper (parentAt (1+4*t))=964313+1259712*t := by unfold upper parentAt; omega
  rw [inForm,ForwardSourceReduction.iterate_on_ray (by decide : 2^6∣1259712)]
  rfl

private theorem one_cap (t i : ℕ) (hi : i≤6) : shortcutStep^[i] (upper (parentAt (1+4*t)))≤ oneHeight t := by
  have inForm : upper (parentAt (1+4*t))=964313+1259712*t := by unfold upper parentAt; omega
  have rows : ∀ j : Fin 7, shortcutStep^[j.val] 964313≤1627280 ∧
    shortcutSlope j.val 964313*(1259712/2^j.val)≤2125764 := by decide +kernel
  obtain ⟨start,width⟩ := rows ⟨i,by omega⟩
  change shortcutStep^[i] 964313≤1627280 at start
  change shortcutSlope i 964313*(1259712/2^i)≤2125764 at width
  rw [inForm,ForwardSourceReduction.iterate_on_ray ((Nat.pow_dvd_pow 2 hi).trans (by decide : 2^6 ∣ 1259712))]
  exact Nat.add_le_add start (Nat.mul_le_mul_right t width)

private theorem one_admits (t : ℕ) : SourceWalletOrbit.Accept (origin (1+4*t)) (parentAt (1+4*t)) (oneHeight t) := by
  let C := parentAt (1+4*t)
  let H := oneHeight t
  have pos : 0<C := by dsimp [C,parentAt]; omega
  have cCap : C≤ H := by dsimp [C,H,parentAt,oneHeight]; omega
  have up : 0<upper C := by unfold upper; omega
  have uCap : upper C≤ H := one_cap t 0 (by decide)
  let a : Fin H := vertex C pos cCap
  let b : Fin H := vertex (upper C) up uCap
  have av : value a=C := value_vertex pos cCap
  have bv : value b=upper C := value_vertex up uCap
  have actual : value (stopped^[6] b)=406820+531441*t := by
    rw [value_iterate_stopped b 6 (fun i hi => by rw [bv]; exact one_cap t i hi),bv]
    exact one_upper_clock t
  refine ⟨a,b,av,bv,Or.inr ⟨⟨a,?_,SimpleGraph.Reachable.refl _⟩,stopped^[6] b,?_,reaches_iterate_stopped b 6⟩⟩
  · rw [av]; dsimp [C,parentAt,origin]; omega
  · rw [actual]; unfold origin; omega

/-- The exact all-path threshold on the 1 mod 4 family. -/
theorem one_accept_iff (t M : ℕ) : SourceWalletOrbit.Accept (origin (1+4*t)) (parentAt (1+4*t)) M ↔ oneHeight t≤ M :=
  ⟨one_necessary t M,fun room => accept_mono room (one_admits t)⟩

/-- Every original source on this separate 1 mod 4 phase drops at clock eight. -/
theorem one_not_live (t : ℕ) : TriplingOneFamilySparseRequests.drops (origin (1+4*t)) (origin (1+4*t)).size (origin (1+4*t))=true := by
  let n := origin (1+4*t)
  have pos : 0<n := by dsimp [n,origin]; omega
  have small : 2^7≤ n := by dsimp [n,origin]; omega
  have sz : n.size=n.log2+1 := Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
    (Nat.lt_size.mpr (Nat.log2_self_le pos.ne'))
  have clock : shortcutStep^[8] n=406820+531441*t := by
    have form : n=428583+559872*t := by dsimp [n,origin]; omega
    rw [form,ForwardSourceReduction.iterate_on_ray (by decide : 2^8∣559872)]
    rfl
  change TriplingOneFamilySparseRequests.drops n n.size n=true
  cases hh : TriplingOneFamilySparseRequests.drops n n.size n with
  | true => rfl
  | false =>
    rw [sz] at hh
    have live := (FullHorizonOccupancy.live_iff_drops pos).mpr hh
    have within : 8≤ n.log2+1 := by
      by_contra failure
      have pow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : n.log2+1≤7)
      exact (Nat.not_lt_of_ge (pow.trans small)) Nat.lt_log2_self
    have stays := live.2 8 within
    rw [clock] at stays
    dsimp [n,origin] at stays
    omega

#print axioms accept_mono
#print axioms one_accept_iff
#print axioms one_not_live

#print axioms six_necessary
#print axioms one_necessary
end CollatzConjecture.HardSquareCheapThreshold
