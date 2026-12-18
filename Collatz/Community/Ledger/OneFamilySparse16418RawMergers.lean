import Collatz.Community.Ledger.OneFamilySparseRelativeCylinders

namespace CollatzConjecture.OneFamilySparse16418RawMergers
open TriplingOneFamilySparseRequests OneFamilySparseRelativeCylinders

/-- Original raw binary addresses on which both endpoints meet at the common clock. -/
def families : List (ℕ × ℕ) :=
  [(21, 2044331), (22, 3617195), (23, 471467), (24, 1615755), (24, 7877019),
   (24, 15151531), (25, 5810059), (25, 12071323), (25, 19345835), (26, 10957227),
   (26, 20242843), (26, 37237147), (26, 43717291), (26, 45393803), (26, 61936299),
   (26, 64530315), (27, 27734443), (27, 70574491), (27, 77143213), (27, 81307531),
   (27, 94048939), (27, 95725451), (27, 112267947), (27, 121123227), (28, 11604651),
   (28, 47753099), (28, 87568795), (28, 104128923), (28, 128397739), (28, 261821099),
   (28, 263497611), (29, 20752267), (29, 37294763), (29, 55024813), (29, 56955563),
   (29, 60073867), (29, 61689217), (29, 89723563), (29, 129819035), (29, 137305261),
   (29, 169140635), (29, 194712235), (29, 196388747), (29, 208736939), (29, 211345819),
   (29, 212931243), (29, 215555245), (29, 240196781), (29, 270602923), (29, 287921665),
   (29, 292098731), (29, 305455515), (29, 357506221), (29, 368115435), (29, 373625515),
   (29, 378359169), (29, 378870957), (29, 383297419), (29, 386997421), (29, 392893099),
   (29, 419372205), (29, 423113115), (29, 429464749), (29, 441565595), (29, 461626179),
   (29, 463942059), (29, 489987245), (29, 530750637), (30, 81337517), (30, 157881003),
   (30, 180826539), (30, 223288493), (30, 239407787), (30, 244141441), (30, 249079691),
   (30, 285154477), (30, 300487339), (30, 327408451), (30, 355769517), (30, 396532909),
   (30, 409416107), (30, 439673243), (30, 457677997), (30, 471282091), (30, 532472219),
   (30, 539958445), (30, 540613805), (30, 571793819), (30, 611390123), (30, 613999003),
   (30, 673256107), (30, 682564781), (30, 690574849), (30, 789650605), (30, 795546283),
   (30, 810496427), (30, 825766299), (30, 832117933), (30, 844218779), (30, 865800875),
   (30, 866595243), (30, 867477387), (30, 884019883), (30, 911684011), (30, 932256941),
   (30, 960276363), (30, 960967083), (30, 976818859), (30, 996479659), (30, 999597963),
   (30, 1001213313), (30, 1029247659)]

theorem checked : families.all (fun c => decide (c.2 < 2^c.1) && meeting c.1 c.2) = true := by
  set_option maxRecDepth 65536 in
  set_option maxHeartbeats 5000000 in
  decide +kernel

/-- The height-one E4 selector for these 112 whole original buyer families. -/
theorem original {v : ℕ} (chosen : ∃ c ∈ families, selected c.1 c.2 v)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) : Q P (10+144*v) := by
  obtain ⟨c, member, reading⟩ := chosen
  have result := List.all_eq_true.mp checked c member
  simp only [Bool.and_eq_true, decide_eq_true_eq] at result
  exact OneFamilySparseRelativeCylinders.original _ _ _ result.1 result.2 reading inv

theorem original368115435 (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Q P (10+144*(368115435+536870912*j)) := by
  apply original _ inv
  refine ⟨(29,368115435), by decide +kernel, ?_⟩
  apply (selects _ _ _).2
  change (368115435+536870912*j) % 536870912 = 368115435 % 536870912
  simp [Nat.add_mod]

#print axioms checked
#print axioms original
#print axioms original368115435
end CollatzConjecture.OneFamilySparse16418RawMergers
