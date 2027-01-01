import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace CollatzConjecture.Row314NearMoveFourGrowth

/-- A complete natural-parameter move ray, not merely its congruence hull. -/
private structure Move where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq, Repr

private def Hits (r : Move) (source target : ℕ) : Prop :=
  ∃ t : ℕ, source = r.a + r.b*t ∧ target = r.c + r.d*t

private def leftPeriod (l r : Move) : ℕ := r.b / Nat.gcd r.b l.d
private def rightPeriod (l r : Move) : ℕ := l.d / Nat.gcd l.d r.b

private def join (l r : Move) (s : ℕ × ℕ) : Move :=
  ⟨l.a+l.b*s.1, l.b*leftPeriod l r,
    r.c+r.d*s.2, r.d*rightPeriod l r⟩

private def seedOK (l r : Move) (s : ℕ × ℕ) : Bool :=
  decide (0 < l.d ∧ 0 < r.b ∧
    l.c+l.d*s.1 = r.a+r.b*s.2 ∧
    l.d*leftPeriod l r = r.b*rightPeriod l r ∧
    (s.1 < leftPeriod l r ∨ s.2 < rightPeriod l r))

private theorem join_complete {l r : Move} {s : ℕ × ℕ}
    (ok : seedOK l r s = true) {x y z : ℕ}
    (first : Hits l x y) (second : Hits r y z) : Hits (join l r s) x z := by
  obtain ⟨pd, pb, seed, balance, minimal⟩ := of_decide_eq_true ok
  obtain ⟨u, hx, hy⟩ := first
  obtain ⟨v, hy', hz⟩ := second
  have meet : l.c+l.d*u = r.a+r.b*v := hy.symm.trans hy'
  have params : ∃ k, u = s.1+leftPeriod l r*k ∧
      v = s.2+rightPeriod l r*k := by
    rcases minimal with small | small
    · have same : Nat.ModEq r.b (l.c+l.d*u) (l.c+l.d*s.1) := by
        unfold Nat.ModEq
        rw [meet, seed]
        simp [Nat.add_mod, Nat.mul_mod]
      have cancel := (same.add_left_cancel' l.c).cancel_left_div_gcd pb
      have rem : u % leftPeriod l r = s.1 := by
        simpa only [Nat.mod_eq_of_lt small] using
          (show u % leftPeriod l r = s.1 % leftPeriod l r from cancel)
      let k := u / leftPeriod l r
      have hu : u = s.1+leftPeriod l r*k := by
        calc
          u = u % leftPeriod l r + leftPeriod l r*k := (Nat.mod_add_div _ _).symm
          _ = _ := by rw [rem]
      have scale := congrArg (fun n : ℕ => n*k) balance
      have hv : r.b*v = r.b*(s.2+rightPeriod l r*k) := by
        rw [hu] at meet
        nlinarith only [meet, seed, scale]
      exact ⟨k, hu, Nat.eq_of_mul_eq_mul_left pb hv⟩
    · have same : Nat.ModEq l.d (r.a+r.b*v) (r.a+r.b*s.2) := by
        unfold Nat.ModEq
        rw [← meet, ← seed]
        simp [Nat.add_mod, Nat.mul_mod]
      have cancel := (same.add_left_cancel' r.a).cancel_left_div_gcd pd
      have rem : v % rightPeriod l r = s.2 := by
        simpa only [Nat.mod_eq_of_lt small] using
          (show v % rightPeriod l r = s.2 % rightPeriod l r from cancel)
      let k := v / rightPeriod l r
      have hv : v = s.2+rightPeriod l r*k := by
        calc
          v = v % rightPeriod l r + rightPeriod l r*k := (Nat.mod_add_div _ _).symm
          _ = _ := by rw [rem]
      have scale := congrArg (fun n : ℕ => n*k) balance
      have hu : l.d*u = l.d*(s.1+leftPeriod l r*k) := by
        rw [hv] at meet
        nlinarith only [meet, seed, scale]
      exact ⟨k, Nat.eq_of_mul_eq_mul_left pd hu, hv⟩
  obtain ⟨k, hu, hv⟩ := params
  refine ⟨k, ?_, ?_⟩
  · rw [hx, hu]
    simp only [join]
    ring
  · rw [hz, hv]
    simp only [join]
    ring

private def apart (l r : Move) : Bool :=
  decide (l.c % Nat.gcd l.d r.b ≠ r.a % Nat.gcd l.d r.b)

private theorem apart_sound {l r : Move} (ok : apart l r = true)
    {x y z : ℕ} (first : Hits l x y) (second : Hits r y z) : False := by
  obtain ⟨u, _, hy⟩ := first
  obtain ⟨v, hy', _⟩ := second
  have eq := congrArg (fun n => n % Nat.gcd l.d r.b) (hy.symm.trans hy')
  have dl : l.d % Nat.gcd l.d r.b = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
  have dr : r.b % Nat.gcd l.d r.b = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)
  have neq : l.c % Nat.gcd l.d r.b ≠ r.a % Nat.gcd l.d r.b :=
    of_decide_eq_true ok
  apply neq
  simpa only [Nat.add_mod, Nat.mul_mod, dl, dr, zero_mul,
    Nat.zero_mod, Nat.add_zero, Nat.mod_mod] using eq

private def grows (r : Move) : Bool := decide (r.a < r.c ∧ r.b ≤ r.d)

private theorem grows_sound {r : Move} (ok : grows r = true)
    {x y : ℕ} (hit : Hits r x y) : x < y := by
  obtain ⟨ha, hb⟩ := of_decide_eq_true ok
  obtain ⟨t, rfl, rfl⟩ := hit
  have ht := Nat.mul_le_mul_right t hb
  omega

private def lower (r : Move) : Bool :=
  decide (10*r.a ≤ 21*r.c ∧ 10*r.b ≤ 21*r.d)

private theorem lower_sound {r : Move} (ok : lower r = true)
    {x y : ℕ} (hit : Hits r x y) : 10*x ≤ 21*y := by
  obtain ⟨ha, hb⟩ := of_decide_eq_true ok
  obtain ⟨t, rfl, rfl⟩ := hit
  have ht := Nat.mul_le_mul_right t hb
  nlinarith only [ha, ht]

private def pairOK (seeds : List (ℕ × ℕ)) (next : List Move)
    (l r : Move) : Bool :=
  apart l r || seeds.any (fun s => seedOK l r s &&
    (grows (join l r s) || decide (join l r s ∈ next)))

private theorem pair_sound {seeds : List (ℕ × ℕ)} {next : List Move}
    {l r : Move} (ok : pairOK seeds next l r = true)
    {x y z : ℕ} (first : Hits l x y) (second : Hits r y z) (small : z ≤ x) :
    ∃ q ∈ next, Hits q x z := by
  rcases Bool.or_eq_true_iff.mp ok with miss | joined
  · exact (apart_sound miss first second).elim
  obtain ⟨s, _, hs⟩ := List.any_eq_true.mp joined
  obtain ⟨seed, outcome⟩ := Bool.and_eq_true_iff.mp hs
  have hit := join_complete seed first second
  rcases Bool.or_eq_true_iff.mp outcome with growth | kept
  · exact (Nat.not_lt_of_ge small (grows_sound growth hit)).elim
  · exact ⟨join l r s, of_decide_eq_true kept, hit⟩

private def stageOK (near prev next : List Move) (seeds : List (ℕ × ℕ)) : Bool :=
  prev.all lower && prev.all (fun l => near.all (pairOK seeds next l))

private theorem advance {R : ℕ → ℕ → Prop} {near prev next : List Move}
    {seeds : List (ℕ × ℕ)}
    (complete : ∀ x y, R x y → 10*y ≤ 21*x → ∃ r ∈ near, Hits r x y)
    (checked : stageOK near prev next seeds = true)
    {x y z : ℕ} (old : ∃ l ∈ prev, Hits l x y)
    (step : R y z) (small : z ≤ x) : ∃ r ∈ next, Hits r x z := by
  obtain ⟨l, mem, hit⟩ := old
  obtain ⟨bounds, pairs⟩ := Bool.and_eq_true_iff.mp checked
  have bound := lower_sound (List.all_eq_true.mp bounds l mem) hit
  have nearStep : 10*z ≤ 21*y := le_trans (Nat.mul_le_mul_left 10 small) bound
  obtain ⟨r, hr, joint⟩ := complete y z step nearStep
  exact pair_sound
    (List.all_eq_true.mp (List.all_eq_true.mp pairs l mem) r hr) hit joint small

private def rawNear : List Move := [
  ⟨49443922, 918330048, 73167634, 1358954496⟩,
  ⟨151480594, 306110016, 224162578, 452984832⟩,
  ⟨244699282, 2754990144, 241405714, 2717908992⟩,
  ⟨253517266, 306110016, 375157522, 452984832⟩,
  ⟨355553938, 918330048, 526152466, 1358954496⟩,
  ⟨590733586, 918330048, 655630354, 1019215872⟩,
  ⟨661663954, 918330048, 979137298, 1358954496⟩,
  ⟨794806930, 918330048, 1568218258, 1811939328⟩,
  ⟨3531707794, 8264970432, 3097042066, 7247757312⟩,
  ⟨5721507154, 669462604992, 11892933586, 1391569403904⟩,
  ⟨7205027986, 8264970432, 3554025490, 4076863488⟩,
  ⟨13884422482, 24794911296, 27395086546, 48922361856⟩,
  ⟨44675760466, 223154201664, 69648499666, 347892350976⟩,
  ⟨58845141010, 2008387814976, 81545105170, 2783138807808⟩,
  ⟨149715808210, 669462604992, 155602371538, 695784701952⟩,
  ⟨149715808210, 669462604992, 276626438290, 1236950581248⟩,
  ⟨297140910418, 2008387814976, 411765294034, 2783138807808⟩,
  ⟨324359031826, 18075490334784, 399540457234, 22265110462464⟩,
  ⟨853176798802, 6025163444928, 1576395050770, 11132555231232⟩,
  ⟨1061563909330, 2008387814976, 1471070323666, 2783138807808⟩,
  ⟨1844626391506, 6025163444928, 1704136773394, 5566277615616⟩,
  ⟨3576711662866, 18075490334784, 4405738311442, 22265110462464⟩
]

/-- The 22 complete natural-parameter move rays, as source base/stride and target base/stride. -/
def nearMoves : List (ℕ × ℕ × ℕ × ℕ) :=
  rawNear.map (fun r => (r.a, r.b, r.c, r.d))

private def initial : List Move := [⟨0, 1, 0, 1⟩]

private def bad1 : List Move := [
  ⟨244699282, 2754990144, 241405714, 2717908992⟩,
  ⟨3531707794, 8264970432, 3097042066, 7247757312⟩,
  ⟨7205027986, 8264970432, 3554025490, 4076863488⟩,
  ⟨1844626391506, 6025163444928, 1704136773394, 5566277615616⟩
]

private def bad2 : List Move := [
  ⟨338404481075602, 4392344151352512, 329356187803666, 4274901208793088⟩,
  ⟨2091554042154855634, 3202018886335981248, 1906250548741391314, 2918332558536081408⟩,
  ⟨6311678938373175634, 28818169977023831232, 5113323478782021394, 23346660468288651264⟩
]

private def bad3 : List Move := [
  ⟨48246695375671813169686009618, 100482745541253223144994212032, 48146055000880565386168733458, 100273143182115802266829062144⟩
]

private def seeds : List (ℕ × ℕ) := [
  (49443922, 0),
  (151480594, 0),
  (244699282, 0),
  (253517266, 0),
  (355553938, 0),
  (590733586, 0),
  (661663954, 0),
  (794806930, 0),
  (3531707794, 0),
  (5721507154, 0),
  (7205027986, 0),
  (13884422482, 0),
  (44675760466, 0),
  (58845141010, 0),
  (149715808210, 0),
  (297140910418, 0),
  (324359031826, 0),
  (853176798802, 0),
  (1061563909330, 0),
  (1844626391506, 0),
  (3576711662866, 0),
  (329521967, 445935),
  (2512990934, 377864),
  (40944, 323146),
  (513336, 4051416),
  (4118958, 1204005),
  (253062495, 2739713),
  (763666245, 918625),
  (45297195, 125541871),
  (364358382, 112202760),
  (51324794, 596629065014767),
  (1674176237, 2162399107879944),
  (216802231, 10824324384616416335863279),
  (2543431003, 14109593513765397602505736)
]

private theorem checked0 : stageOK rawNear initial bad1 seeds = true := by
  decide +kernel

private theorem checked1 : stageOK rawNear bad1 bad2 seeds = true := by
  decide +kernel

private theorem checked2 : stageOK rawNear bad2 bad3 seeds = true := by
  decide +kernel

private theorem checked3 : stageOK rawNear bad3 [] seeds = true := by
  decide +kernel



theorem four_growth {R : ℕ → ℕ → Prop}
    (complete : ∀ x y, R x y → 10*y ≤ 21*x →
      ∃ r ∈ nearMoves, ∃ t : ℕ,
        x = r.1+r.2.1*t ∧ y = r.2.2.1+r.2.2.2*t)
    (b0 b1 b2 b3 b4 : ℕ)
    (s1 : R b0 b1) (s2 : R b1 b2) (s3 : R b2 b3) (s4 : R b3 b4)
    (h1 : b1 ≤ b0) (h2 : b2 ≤ b0) (h3 : b3 ≤ b0) : b0 < b4 := by
  by_contra failure
  have covered : ∀ x y, R x y → 10*y ≤ 21*x → ∃ r ∈ rawNear, Hits r x y := by
    intro x y step near
    obtain ⟨r, mem, t, hx, hy⟩ := complete x y step near
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp mem
    exact ⟨q, hq, t, hx, hy⟩
  have h4 : b4 ≤ b0 := Nat.le_of_not_gt failure
  have start : ∃ r ∈ initial, Hits r b0 b0 :=
    ⟨⟨0, 1, 0, 1⟩, by simp [initial], b0, by simp, by simp⟩
  have first := advance covered checked0 start s1 h1
  have second := advance covered checked1 first s2 h2
  have third := advance covered checked2 second s3 h3
  have fourth := advance covered checked3 third s4 h4
  simpa using fourth

#print axioms four_growth

end CollatzConjecture.Row314NearMoveFourGrowth
