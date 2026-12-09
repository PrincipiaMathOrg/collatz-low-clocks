import Collatz.Ledger.CycleRealization

/-! Semantic and arithmetic proof of the complete HV16 three-substitution
obstruction. The final finite certificates are supplied in ThreeEditObstruction.
No global Collatz claim is made by this module. -/

/-! A finite ternary obstruction certificate for HV16.  Arithmetic is performed
on signed numerators with the fixed dyadic denominator 2^33. -/

namespace CollatzConjecture.ThreeEdit

def scale : ℤ := 2 ^ 33

def cutLength (d : ℕ) : ℕ := if d = 4 then 8 else 9

def tailBase (p a b : ℕ) : List ℕ := List.replicate p 1 ++ [2,a,b]

def inverseNum (e : ℕ) (x : ℤ) : ℤ := ((2 : ℤ) ^ e * x - scale) / 3

def terminalCheck (d initial remaining cost : ℕ) (x : ℤ) : Bool :=
  decide (d = 0 ∧ remaining = 3 ∧ x = -scale ∧ cost = initial)

def reverseCheck (d limit initial : ℕ) : List ℕ → ℕ → ℤ → ℕ → Bool
  | [], budget, x, cost =>
      if (2 : ℕ) ^ cost * 3 ^ d ≤ 2 ^ limit then
        terminalCheck d initial budget cost x
      else true
  | a :: w, budget, x, cost =>
      if (2 : ℕ) ^ (cost + w.length + 1) * 3 ^ d > 2 ^ limit then true
      else (List.range 16).all fun i =>
        let e := i + 1
        if (e = a ∨ 0 < budget) ∧ (2 ^ e * x - scale) % 3 = 0 then
          reverseCheck d limit initial w (if e = a then budget else budget - 1)
            (inverseNum e x) (cost + e)
        else true

def certificate (a b d : ℕ) : Bool :=
  let p := cutLength d
  let initial := p + 2 + a + b
  let num : ℤ := (2 ^ (a + 1) - 3) * 2 ^ (33 - (a + b + 1))
  reverseCheck d (initial + d) initial (tailBase p a b).reverse 3 num 0

end CollatzConjecture.ThreeEdit

namespace CollatzConjecture.ThreeEdit

def edits : List ℕ → List ℕ → ℕ
  | a :: w, e :: v => (if e = a then 0 else 1) + edits w v
  | _, _ => 0

def BackPath : List ℕ → ℤ → ℤ → Prop
  | [], x, z => x = z
  | e :: v, x, z => ∃ y : ℤ, 3 * y = 2 ^ e * x - scale ∧ BackPath v y z

theorem sum_ge_length {v : List ℕ} (hv : ∀ e ∈ v, 1 ≤ e) : v.length ≤ v.sum := by
  induction v with
  | nil => simp
  | cons e v ih =>
      have he := hv e (by simp)
      have hi := ih (fun a ha => hv a (by simp [ha]))
      simp only [List.length_cons, List.sum_cons]
      omega

theorem reverseCheck_sound (d limit initial : ℕ) (w : List ℕ) (budget : ℕ) (x : ℤ)
    (cost : ℕ) (hc : reverseCheck d limit initial w budget x cost = true)
    {v : List ℕ} {z : ℤ} (hl : v.length = w.length)
    (hv : ∀ e ∈ v, 1 ≤ e ∧ e ≤ 16) (hed : edits w v ≤ budget)
    (hp : BackPath v x z)
    (hcost : 2 ^ (cost + v.sum) * 3 ^ d ≤ 2 ^ limit) :
    d = 0 ∧ budget - edits w v = 3 ∧ z = -scale ∧ cost + v.sum = initial := by
  induction w generalizing v budget x cost with
  | nil =>
      have hnil : v = [] := List.length_eq_zero_iff.mp (by simpa using hl)
      subst v
      simp only [BackPath] at hp
      subst z
      simp only [List.sum_nil, Nat.add_zero] at hcost
      simpa [reverseCheck, terminalCheck, hcost, edits] using hc
  | cons a w ih =>
      cases v with
      | nil => simp at hl
      | cons e v =>
          have hev := hv e (by simp)
          have hvs : ∀ b ∈ v, 1 ≤ b ∧ b ≤ 16 := fun b hb => hv b (by simp [hb])
          have hlen : v.length = w.length := by simpa using hl
          have hmin : w.length + 1 ≤ e + v.sum := by
            have hh := sum_ge_length (fun b hb => (hvs b hb).1)
            omega
          have hnot : ¬2 ^ (cost + w.length + 1) * 3 ^ d > 2 ^ limit := by
            have hpow : (2 : ℕ) ^ (cost + w.length + 1) ≤ 2 ^ (cost + (e + v.sum)) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have hmul := Nat.mul_le_mul_right (3 ^ d) hpow
            simp only [List.sum_cons] at hcost
            omega
          simp only [reverseCheck, ite_eq_right hnot, List.all_eq_true] at hc
          obtain ⟨y, hy, htail⟩ := hp
          have hm : (2 ^ e * x - scale) % 3 = 0 := by omega
          have hm' : inverseNum e x = y := by dsimp [inverseNum]; omega
          have hallowed : e = a ∨ 0 < budget := by
            by_cases hea : e = a
            · exact Or.inl hea
            · right
              simp only [edits, hea, ite_false] at hed
              omega
          have hi : e - 1 ∈ List.range 16 := List.mem_range.mpr (by omega)
          have heq : e - 1 + 1 = e := by omega
          have hstep := hc (e - 1) hi
          rw [heq, ite_eq_left ⟨hallowed, hm⟩, hm'] at hstep
          have hed' : edits w v ≤ (if e = a then budget else budget - 1) := by
            simp only [edits] at hed
            split_ifs at * <;> omega
          have hcost' : 2 ^ ((cost + e) + v.sum) * 3 ^ d ≤ 2 ^ limit := by
            simpa [Nat.add_assoc] using hcost
          have hh := ih _ _ _ hstep hlen hvs hed' htail hcost'
          obtain ⟨hd, hb, hz, hs⟩ := hh
          refine ⟨hd, ?_, hz, by simpa [List.sum_cons, Nat.add_assoc] using hs⟩
          simp only [edits]
          split_ifs at hb ⊢ <;> omega

theorem backPath_append_iff (a b : List ℕ) (x z : ℤ) :
    BackPath (a ++ b) x z ↔ ∃ y, BackPath a x y ∧ BackPath b y z := by
  induction a generalizing x with
  | nil => simp [BackPath]
  | cons e a ih =>
      simp only [List.cons_append, BackPath, ih]
      constructor
      · rintro ⟨u, hu, y, ha, hb⟩
        exact ⟨y, ⟨u, hu, ha⟩, hb⟩
      · rintro ⟨y, ⟨u, hu, ha⟩, hb⟩
        exact ⟨u, hu, y, ha, hb⟩

theorem edits_append {a b v w : List ℕ} (h : a.length = v.length) :
    edits (a ++ b) (v ++ w) = edits a v + edits b w := by
  induction a generalizing v with
  | nil => have : v = [] := List.length_eq_zero_iff.mp h.symm; subst v; simp [edits]
  | cons e a ih =>
      cases v with
      | nil => simp at h
      | cons f v => simp only [List.cons_append, edits, ih (by simpa using h), Nat.add_assoc]

theorem edits_reverse {a v : List ℕ} (h : a.length = v.length) :
    edits a.reverse v.reverse = edits a v := by
  induction a generalizing v with
  | nil => have : v = [] := List.length_eq_zero_iff.mp h.symm; subst v; rfl
  | cons e a ih =>
      cases v with
      | nil => simp at h
      | cons f v =>
          rw [List.reverse_cons, List.reverse_cons, edits_append (by simpa using h)]
          simp only [edits, ih (by simpa using h)]
          omega

theorem edits_eq_zero_iff {a v : List ℕ} (h : a.length = v.length) :
    edits a v = 0 ↔ a = v := by
  induction a generalizing v with
  | nil => have : v = [] := List.length_eq_zero_iff.mp h.symm; subst v; simp [edits]
  | cons e a ih =>
      cases v with
      | nil => simp at h
      | cons f v =>
          rw [edits]
          simp only [Nat.add_eq_zero_iff, ih (by simpa using h), List.cons.injEq]
          by_cases he : f = e
          · simp [he]
          · simp [he, Ne.symm he]

theorem eq_replicate_of_sum_eq_length {v : List ℕ}
    (hv : ∀ e ∈ v, 1 ≤ e) (hs : v.sum = v.length) : v = List.replicate v.length 1 := by
  induction v with
  | nil => rfl
  | cons e v ih =>
      have he := hv e (by simp)
      have hv' : ∀ a ∈ v, 1 ≤ a := fun a ha => hv a (by simp [ha])
      have hl := sum_ge_length hv'
      simp only [List.sum_cons, List.length_cons] at hs
      have heq : e = 1 := by omega
      subst e
      have hi := ih hv' (by omega)
      simpa only [List.length_cons, List.replicate_succ] using congrArg (List.cons 1) hi

end CollatzConjecture.ThreeEdit

namespace CollatzConjecture.ThreeEdit

def revNumerator : List ℕ → ℕ
  | [] => 0
  | _e :: v => 2 ^ v.sum + 3 * revNumerator v

theorem revNumerator_eq (v : List ℕ) : revNumerator v = wordNumerator v.reverse := by
  induction v with
  | nil => rfl
  | cons e v ih => simp [revNumerator, List.reverse_cons, wordNumerator_append,
      wordNumerator, ih, Nat.add_comm, Nat.mul_comm]

theorem backPath_of_equation (v : List ℕ) (x z : ℤ)
    (h : 3 ^ v.length * z + scale * (revNumerator v : ℤ) = 2 ^ v.sum * x) :
    BackPath v x z := by
  induction v generalizing x with
  | nil => simpa [BackPath, revNumerator] using h.symm
  | cons e v ih =>
      have he : 3 * (3 ^ v.length * z + scale * (revNumerator v : ℤ)) =
          2 ^ v.sum * (2 ^ e * x - scale) := by
        simp only [List.length_cons, List.sum_cons, revNumerator, Nat.cast_add,
          Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ, pow_add] at h
        linear_combination h
      have hd : (3 : ℤ) ∣ 2 ^ v.sum * (2 ^ e * x - scale) := ⟨_, he.symm⟩
      have hco : IsCoprime (3 : ℤ) (2 ^ v.sum) :=
        (show IsCoprime (3 : ℤ) 2 from ⟨1, -1, by norm_num⟩).pow_right
      have hd' : (3 : ℤ) ∣ 2 ^ e * x - scale := hco.dvd_of_dvd_mul_left hd
      obtain ⟨y, hy⟩ := hd'
      have hy' : 3 * y = 2 ^ e * x - scale := by omega
      have ht : 3 ^ v.length * z + scale * (revNumerator v : ℤ) = 2 ^ v.sum * y := by
        rw [← hy'] at he
        nlinarith only [he]
      exact ⟨y, hy', ih y ht⟩

theorem numerator_ones (F : ℕ) :
    wordNumerator (List.replicate F 1) + 2 ^ F = 3 ^ F := by
  induction F with
  | zero => simp [wordNumerator]
  | succ F ih =>
      simp only [List.replicate_succ, wordNumerator, List.length_replicate,
        pow_succ]
      omega

theorem target_numerator (F a b : ℕ) (ha : 1 ≤ a) :
    wordNumerator (tailBase F a b) =
      3 ^ (F + 3) + 2 ^ (F + 1) * (2 ^ (a + 1) - 3) := by
  have hh := numerator_ones F
  have hp : 3 ≤ 2 ^ (a + 1) := by
    have ht : (2 : ℕ) ^ 2 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hd : 2 ^ (a + 1) - 3 + 3 = 2 ^ (a + 1) := Nat.sub_add_cancel hp
  have hnum : wordNumerator (tailBase F a b) =
      27 * wordNumerator (List.replicate F 1) + 2 ^ F * (21 + 4 * 2 ^ a) := by
    simp [tailBase, wordNumerator_append, wordNumerator]
    ring
  have hc : 21 + 4 * 2 ^ a = 27 + 2 * (2 ^ (a + 1) - 3) := by
    have hh' : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
    omega
  have h3 : (3 : ℕ) ^ (F + 3) = 27 * 3 ^ F := by rw [pow_add]; norm_num; ring
  have h2 : (2 : ℕ) ^ (F + 1) = 2 * 2 ^ F := by rw [pow_succ]; ring
  rw [hnum, hc, h3, h2, ← hh]
  ring

theorem target_endpoint {F a b c n y : ℕ} (ha : 1 ≤ a)
    (hn : n + 1 = 2 ^ (F + 1) * c)
    (hp : AffineWord (tailBase F a b) n y) :
    2 ^ (a + b + 1) * y = 3 ^ (F + 3) * c + (2 ^ (a + 1) - 3) := by
  have hh := affineWord_formula hp
  rw [target_numerator F a b ha] at hh
  have hl : (tailBase F a b).length = F + 3 := by simp [tailBase]
  have hs : (tailBase F a b).sum = (F + 1) + (a + b + 1) := by simp [tailBase]; omega
  rw [hl, hs, pow_add] at hh
  have hne := congrArg (fun z : ℕ => 3 ^ (F + 3) * z) hn
  have hf : 0 < (2 : ℕ) ^ (F + 1) := by positivity
  apply Nat.mul_left_cancel hf
  calc
    2 ^ (F + 1) * (2 ^ (a + b + 1) * y) =
        3 ^ (F + 3) * (n + 1) + 2 ^ (F + 1) * (2 ^ (a + 1) - 3) := by
      nlinarith only [hh]
    _ = 2 ^ (F + 1) * (3 ^ (F + 3) * c + (2 ^ (a + 1) - 3)) := by rw [hn]; ring

theorem reference_path {F a b c n y u d : ℕ} {v : List ℕ}
    (ha : 1 ≤ a ∧ a ≤ 16) (hb : 1 ≤ b ∧ b ≤ 16) (hd : d ≤ F)
    (hn : n + 1 = 2 ^ (F + 1) * c)
    (ht : AffineWord (tailBase F a b) n y) (hv : AffineWord v u y)
    (hl : v.length = F - d + 3) :
    ∃ z : ℤ, BackPath v.reverse
      ((2 ^ (a + 1) - 3) * 2 ^ (33 - (a + b + 1))) z := by
  have hq : a + b + 1 ≤ 33 := by omega
  have he := target_endpoint ha.1 hn ht
  have hev := affineWord_formula hv
  have he' := congrArg (fun x : ℕ => (x : ℤ)) he
  have hev' := congrArg (fun x : ℕ => (x : ℤ)) hev
  push_cast at he' hev'
  have ha' : 3 ≤ (2 : ℕ) ^ (a + 1) := by
    have hh : (2 : ℕ) ^ 2 ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hcast : ((2 ^ (a + 1) - 3 : ℕ) : ℤ) = (2 : ℤ) ^ (a + 1) - 3 := by
    rw [Nat.cast_sub ha', Nat.cast_pow]; norm_num
  rw [hcast] at he'
  have hscale : (2 : ℤ) ^ (a + b + 1) * 2 ^ (33 - (a + b + 1)) = scale := by
    rw [← pow_add, Nat.add_sub_of_le hq]; rfl
  have h3 : (3 : ℤ) ^ (F + 3) = 3 ^ v.length * 3 ^ d := by
    rw [← pow_add, hl]; congr 1; omega
  let z : ℤ := scale * (u : ℤ) - 2 ^ v.sum * 3 ^ d * 2 ^ (33 - (a + b + 1)) * c
  refine ⟨z, backPath_of_equation v.reverse _ z ?_⟩
  rw [List.length_reverse, List.sum_reverse, revNumerator_eq, List.reverse_reverse]
  have hc := congrArg (fun t : ℤ => t * 2 ^ (33 - (a + b + 1))) he'
  dsimp [z]
  rw [h3] at hc
  have hc' : scale * (y : ℤ) =
      (3 ^ v.length * 3 ^ d * c + (2 ^ (a + 1) - 3)) * 2 ^ (33 - (a + b + 1)) := by
    rw [← hscale]
    linear_combination hc
  linear_combination 2 ^ v.sum * hc' - scale * hev'

theorem target_word_of_endpoint {F a b c n y : ℕ} (ha : 1 ≤ a)
    (hn : n + 1 = 2 ^ (F + 1) * c)
    (he : 2 ^ (a + b + 1) * y = 3 ^ (F + 3) * c + (2 ^ (a + 1) - 3)) :
    AffineWord (tailBase F a b) n y := by
  apply affineWord_of_formula
  have hs : (tailBase F a b).sum = (F + 1) + (a + b + 1) := by simp [tailBase]; omega
  have hl : (tailBase F a b).length = F + 3 := by simp [tailBase]
  rw [hs, hl, target_numerator F a b ha, pow_add]
  calc
    _ = 2 ^ (F + 1) * (3 ^ (F + 3) * c + (2 ^ (a + 1) - 3)) := by rw [← he]; ring
    _ = 3 ^ (F + 3) * (n + 1) + 2 ^ (F + 1) * (2 ^ (a + 1) - 3) := by rw [hn]; ring
    _ = _ := by ring

theorem original_ordinary_clock {F a b n y : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : AffineWord (tailBase F a b) n y) :
    collatzStep^[2 * F + 5 + a + b] n = y := by
  have hp : ∀ e ∈ tailBase F a b, 0 < e := by
    intro e he
    simp only [tailBase, List.mem_append, List.mem_replicate, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with ⟨_, rfl⟩ | rfl | rfl | rfl <;> omega
  have hi := iterate_of_affineWord h hp
  have hs : (tailBase F a b).length + (tailBase F a b).sum = 2 * F + 5 + a + b := by
    simp [tailBase]; omega
  simpa [hs] using hi

end CollatzConjecture.ThreeEdit

namespace CollatzConjecture.ThreeEdit

theorem contractive_word_unique
    (hfinite : ∀ a b : Fin 16, ∀ d : Fin 5,
      certificate (a.val + 1) (b.val + 1) d.val = true)
    (F a b d : ℕ) (hF : 12 ≤ F) (ha : 1 ≤ a ∧ a ≤ 16)
    (hb : 1 ≤ b ∧ b ≤ 16) (hd : d ≤ 4)
    {v : List ℕ} {z : ℤ} (hlen : v.length = F - d + 3)
    (hv : ∀ e ∈ v, 1 ≤ e ∧ e ≤ 16)
    (hed : edits (tailBase (F - d) a b) v ≤ 3)
    (hp : BackPath v.reverse
      ((2 ^ (a + 1) - 3) * 2 ^ (33 - (a + b + 1))) z)
    (hcost : 2 ^ v.sum * 3 ^ d ≤ 2 ^ (F + 2 + a + b)) :
    d = 0 ∧ v = tailBase F a b := by
  let p := cutLength d
  let q := F - d - p
  have hpval : p = 8 ∨ p = 9 := by
    dsimp [p, cutLength]; split_ifs <;> omega
  have hpd : p ≤ F - d := by
    dsimp [p, cutLength]; split_ifs <;> omega
  have hFq : F = q + p + d := by dsimp [q]; omega
  have hqv : q ≤ v.length := by omega
  let u := v.take q
  let t := v.drop q
  have huv : u ++ t = v := List.take_append_drop q v
  have hul : u.length = q := List.length_take_of_le hqv
  have htl : t.length = p + 3 := by simp only [t, List.length_drop]; omega
  have hbase : tailBase (F - d) a b = List.replicate q 1 ++ tailBase p a b := by
    dsimp [tailBase]
    rw [← List.append_assoc, ← List.replicate_add]
    congr 2
    omega
  have hud : edits (List.replicate q 1) u + edits (tailBase p a b) t ≤ 3 := by
    rw [hbase, ← huv, edits_append (by simpa using hul.symm)] at hed
    exact hed
  have hub : ∀ e ∈ u, 1 ≤ e ∧ e ≤ 16 :=
    fun e he => hv e (List.mem_of_mem_take he)
  have htb : ∀ e ∈ t, 1 ≤ e ∧ e ≤ 16 :=
    fun e he => hv e (List.mem_of_mem_drop he)
  have huSum : q ≤ u.sum := by rw [← hul]; exact sum_ge_length (fun e he => (hub e he).1)
  have hsum : v.sum = u.sum + t.sum := by rw [← huv, List.sum_append]
  have htcost : 2 ^ t.sum * 3 ^ d ≤ 2 ^ (p + d + 2 + a + b) := by
    have hlower : 2 ^ (q + t.sum) * 3 ^ d ≤ 2 ^ (F + 2 + a + b) := by
      have hh := Nat.mul_le_mul_right (3 ^ d)
        (Nat.pow_le_pow_right (n := 2) (by decide) (Nat.add_le_add_right huSum t.sum))
      rw [← hsum] at hh
      exact hh.trans hcost
    rw [hFq, show q + p + d + 2 + a + b = q + (p + d + 2 + a + b) by omega,
      pow_add, pow_add] at hlower
    simpa [Nat.mul_assoc] using hlower
  have hpath : ∃ m, BackPath t.reverse
      ((2 ^ (a + 1) - 3) * 2 ^ (33 - (a + b + 1))) m ∧ BackPath u.reverse m z := by
    rw [← huv, List.reverse_append, backPath_append_iff] at hp
    exact hp
  obtain ⟨m, hpt, _⟩ := hpath
  let aa : Fin 16 := ⟨a - 1, by omega⟩
  let bb : Fin 16 := ⟨b - 1, by omega⟩
  let dd : Fin 5 := ⟨d, by omega⟩
  have hc := hfinite aa bb dd
  have hae : aa.val + 1 = a := by dsimp [aa]; omega
  have hbe : bb.val + 1 = b := by dsimp [bb]; omega
  rw [hae, hbe] at hc
  change certificate a b d = true at hc
  unfold certificate at hc
  have htedit : edits (tailBase p a b).reverse t.reverse ≤ 3 := by
    rw [edits_reverse (by simp [tailBase, htl])]
    omega
  obtain ⟨hd0, hbudget, _, _⟩ := reverseCheck_sound d (p + 2 + a + b + d)
    (p + 2 + a + b) (tailBase p a b).reverse 3
    ((2 ^ (a + 1) - 3) * 2 ^ (33 - (a + b + 1))) 0 hc
    (by simp [tailBase, htl])
    (by intro e he; exact htb e (List.mem_reverse.mp he)) htedit hpt
    (by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using htcost)
  have htzero : edits (tailBase p a b) t = 0 := by
    rw [edits_reverse (by simp [tailBase, htl])] at hbudget
    omega
  have hteq : t = tailBase p a b :=
    ((edits_eq_zero_iff (by simp [tailBase, htl])).mp htzero).symm
  have htsum : t.sum = p + 2 + a + b := by simp [hteq, tailBase]; omega
  have huSumEq : u.sum = q := by
    rw [hd0, pow_zero, Nat.mul_one] at hcost
    have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcost
    rw [hsum, htsum, hFq, hd0] at hh
    omega
  have hueq : u = List.replicate q 1 := by
    simpa [hul] using eq_replicate_of_sum_eq_length (fun e he => (hub e he).1)
      (huSumEq.trans hul.symm)
  refine ⟨hd0, ?_⟩
  rw [← huv, hueq, hteq, tailBase, ← List.append_assoc, ← List.replicate_add]
  have hqp : q + p = F := by omega
  rw [hqp]
  rfl

end CollatzConjecture.ThreeEdit

namespace CollatzConjecture.ThreeEdit

theorem numerator_bound {v : List ℕ} (hv : ∀ e ∈ v, 1 ≤ e) :
    wordNumerator v + 2 ^ v.sum ≤ 3 ^ v.length * 2 ^ (v.sum - v.length) := by
  induction v with
  | nil => simp [wordNumerator]
  | cons e v ih =>
      have he := hv e (by simp)
      have hv' : ∀ a ∈ v, 1 ≤ a := fun a ha => hv a (by simp [ha])
      have hlen := sum_ge_length hv'
      have hi := ih hv'
      have hg : e + v.sum - (v.length + 1) = (e - 1) + (v.sum - v.length) := by omega
      have heq : e = (e - 1) + 1 := by omega
      have hpow : 2 ^ e * 2 ^ (v.sum - v.length) = 2 * 2 ^ ((e - 1) + (v.sum - v.length)) := by
        conv_lhs => rw [heq, pow_succ]
        rw [pow_add]
        ring
      have hge : 3 ^ v.length ≤ 3 ^ v.length * 2 ^ ((e - 1) + (v.sum - v.length)) :=
        Nat.le_mul_of_pos_right _ (by positivity)
      simp only [wordNumerator, List.sum_cons, List.length_cons, hg]
      calc
        _ = 3 ^ v.length + 2 ^ e * (wordNumerator v + 2 ^ v.sum) := by rw [pow_add]; ring
        _ ≤ 3 ^ v.length + 2 ^ e * (3 ^ v.length * 2 ^ (v.sum - v.length)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left (2 ^ e) hi) _
        _ = 3 ^ v.length + 2 * (3 ^ v.length * 2 ^ ((e - 1) + (v.sum - v.length))) := by
          calc
            _ = 3 ^ v.length + 3 ^ v.length * (2 ^ e * 2 ^ (v.sum - v.length)) := by ring
            _ = _ := by rw [hpow]; ring
        _ ≤ 3 * (3 ^ v.length * 2 ^ ((e - 1) + (v.sum - v.length))) := by omega
        _ = _ := by rw [pow_succ]; ring

theorem expanding_ratio_gap (S T d : ℕ) (hd : d ≤ 4)
    (h : 2 ^ S < 2 ^ T * 3 ^ d) : 9 * 2 ^ S ≤ 8 * (2 ^ T * 3 ^ d) := by
  by_cases hst : S ≤ T
  · have hp : (2 : ℕ) ^ S ≤ 2 ^ T := Nat.pow_le_pow_right (by decide) hst
    by_cases hd0 : d = 0
    · rw [hd0, pow_zero, Nat.mul_one] at h ⊢
      have hST : S + 1 ≤ T := by
        have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
        omega
      have hh : (2 : ℕ) ^ (S + 1) ≤ 2 ^ T := Nat.pow_le_pow_right (by decide) hST
      rw [pow_succ] at hh
      omega
    · have h3 : 3 ≤ (3 : ℕ) ^ d := by
        simpa using Nat.pow_le_pow_right (n := 3) (by decide) (show 1 ≤ d by omega)
      have hm := Nat.mul_le_mul hp h3
      omega
  · let g := S - T
    have hS : S = T + g := by dsimp [g]; omega
    have hp : (2 : ℕ) ^ g < 3 ^ d := by
      rw [hS, pow_add] at h
      exact Nat.lt_of_mul_lt_mul_left h
    have h81 : (3 : ℕ) ^ d ≤ 81 := by
      exact Nat.pow_le_pow_right (by decide) hd
    have hg : g ≤ 6 := by
      by_contra hh
      have h128 : (2 : ℕ) ^ 7 ≤ 2 ^ g := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at h128
      omega
    rw [hS, pow_add]
    have hsmall : 9 * 2 ^ g ≤ 8 * 3 ^ d := by
      interval_cases d <;> interval_cases g <;> norm_num at hp <;> norm_num
    have hm := Nat.mul_le_mul_left (2 ^ T) hsmall
    nlinarith only [hm]

theorem size_obstruction (u n L M A C : ℕ) (hL : 0 < L)
    (hr : 9 * L ≤ 8 * M) (hpre : M * (n + 1) ≤ L * (u + A))
    (hA : L * A ≤ M * C) (hC : 9 * C ≤ n + 1) : n < u := by
  have hsub : n + 1 - C + C = n + 1 := by omega
  have hs := congrArg (fun z => M * z) hsub
  have hx : M * (n + 1 - C) ≤ L * u := by nlinarith only [hs, hpre, hA]
  have hh := Nat.mul_le_mul_right (n + 1 - C) hr
  have hi := Nat.mul_le_mul_left 8 hx
  have hmul : L * (9 * (n + 1 - C)) ≤ L * (8 * u) := by nlinarith only [hh, hi]
  have he := Nat.le_of_mul_le_mul_left hmul hL
  omega

theorem expanding_visitor_large {v w : List ℕ} {n u y d C : ℕ}
    (hw : AffineWord w n y) (hv : AffineWord v u y)
    (hpos : ∀ e ∈ v, 1 ≤ e) (hlen : w.length = v.length + d)
    (hnum : 3 ^ w.length ≤ wordNumerator w) (hd : d ≤ 4)
    (hr : 2 ^ w.sum < 2 ^ v.sum * 3 ^ d)
    (hcost : 2 ^ w.sum ≤ 3 ^ d * C * 2 ^ v.length)
    (hC : 9 * C ≤ n + 1) : n < u := by
  have hwf := affineWord_formula hw
  have hvf := affineWord_formula hv
  have hnb := numerator_bound hpos
  have hvl := sum_ge_length hpos
  have h3 : (3 : ℕ) ^ w.length = 3 ^ v.length * 3 ^ d := by rw [hlen, pow_add]
  have htw : 3 ^ w.length * (n + 1) ≤ 2 ^ w.sum * y := by nlinarith only [hwf, hnum]
  have htv : 2 ^ v.sum * y ≤ 3 ^ v.length * (u + 2 ^ (v.sum - v.length)) := by
    calc
      _ = 3 ^ v.length * u + wordNumerator v := hvf
      _ ≤ 3 ^ v.length * u + (wordNumerator v + 2 ^ v.sum) :=
        Nat.add_le_add_left (Nat.le_add_right (wordNumerator v) (2 ^ v.sum)) _
      _ ≤ 3 ^ v.length * u + 3 ^ v.length * 2 ^ (v.sum - v.length) := Nat.add_le_add_left hnb _
      _ = _ := by ring
  have hh := Nat.mul_le_mul_left (2 ^ v.sum) htw
  have hi := Nat.mul_le_mul_left (2 ^ w.sum) htv
  have hpre : (2 ^ v.sum * 3 ^ d) * (n + 1) ≤
      2 ^ w.sum * (u + 2 ^ (v.sum - v.length)) := by
    have hmul : 3 ^ v.length * ((2 ^ v.sum * 3 ^ d) * (n + 1)) ≤
        3 ^ v.length * (2 ^ w.sum * (u + 2 ^ (v.sum - v.length))) := by
      rw [h3] at hh
      nlinarith only [hh, hi]
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hpow : (2 : ℕ) ^ v.length * 2 ^ (v.sum - v.length) = 2 ^ v.sum := by
    rw [← pow_add, Nat.add_sub_of_le hvl]
  have hA : 2 ^ w.sum * 2 ^ (v.sum - v.length) ≤ (2 ^ v.sum * 3 ^ d) * C := by
    have hm := Nat.mul_le_mul_right (2 ^ (v.sum - v.length)) hcost
    calc
      _ ≤ 3 ^ d * C * 2 ^ v.length * 2 ^ (v.sum - v.length) := hm
      _ = _ := by rw [Nat.mul_assoc _ (2 ^ v.length), hpow]; ring
  exact size_obstruction u n (2 ^ w.sum) (2 ^ v.sum * 3 ^ d)
    (2 ^ (v.sum - v.length)) C (by positivity)
    (expanding_ratio_gap _ _ _ hd hr) hpre hA hC

end CollatzConjecture.ThreeEdit

namespace CollatzConjecture.ThreeEdit

def OddBackPath : List ℕ → ℕ → ℕ → Prop
  | [], x, z => x = z
  | e :: v, x, z => ∃ y, 2 ^ e * x = 3 * y + 1 ∧ OddBackPath v y z

theorem oddBackPath_append (a b : List ℕ) {x y z : ℕ}
    (ha : OddBackPath a x y) (hb : OddBackPath b y z) : OddBackPath (a ++ b) x z := by
  induction a generalizing x with
  | nil => simpa [OddBackPath] using ha ▸ hb
  | cons e a ih =>
      obtain ⟨u, hu, htail⟩ := ha
      exact ⟨u, hu, ih htail⟩

theorem AffineWord.oddBackPath {v : List ℕ} {x y : ℕ} (h : AffineWord v x y) :
    OddBackPath v.reverse y x := by
  induction h with
  | nil x => rfl
  | @cons e v x y z he _ ih =>
      rw [List.reverse_cons]
      exact oddBackPath_append _ _ ih ⟨x, he, rfl⟩

theorem oddBackPath_lower {v : List ℕ} {x z : ℕ}
    (hv : ∀ e ∈ v, 1 ≤ e) (hp : OddBackPath v x z) :
    2 ^ v.length * (x + 1) ≤ 3 ^ v.length * (z + 1) := by
  induction v generalizing x with
  | nil => simpa [OddBackPath] using hp.le
  | cons e v ih =>
      obtain ⟨y, hy, htail⟩ := hp
      have he := hv e (by simp)
      have hi := ih (fun a ha => hv a (by simp [ha])) htail
      have h2 : 2 ≤ (2 : ℕ) ^ e := by
        simpa using Nat.pow_le_pow_right (n := 2) (by decide) he
      have h2x := Nat.mul_le_mul_right x h2
      have hstep : 2 * (x + 1) ≤ 3 * (y + 1) := by omega
      simp only [List.length_cons]
      calc
        _ = 2 ^ v.length * (2 * (x + 1)) := by rw [pow_succ]; ring
        _ ≤ 2 ^ v.length * (3 * (y + 1)) := Nat.mul_le_mul_left _ hstep
        _ = 3 * (2 ^ v.length * (y + 1)) := by ring
        _ ≤ 3 * (3 ^ v.length * (z + 1)) := Nat.mul_le_mul_left _ hi
        _ = _ := by rw [pow_succ]; ring

def noSmallCheck (n : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [], _, x => decide (n ≤ x)
  | a :: w, budget, x =>
      if 3 ^ (w.length + 1) * (n + 1) ≤ 2 ^ (w.length + 1) * (x + 1) then true else
      if x = 0 then true else
      (List.range 16).all fun i =>
        let e := i + 1
        let v := 2 ^ e * x - 1
        if (e = a ∨ 0 < budget) ∧ v % 3 = 0 then
          noSmallCheck n w (if e = a then budget else budget - 1) (v / 3)
        else true

theorem noSmallCheck_sound (n : ℕ) (w : List ℕ) (budget x : ℕ)
    (hc : noSmallCheck n w budget x = true) {v : List ℕ} {z : ℕ}
    (hl : v.length = w.length) (hv : ∀ e ∈ v, 1 ≤ e ∧ e ≤ 16)
    (hed : edits w v ≤ budget) (hp : OddBackPath v x z) : n ≤ z := by
  induction w generalizing v budget x with
  | nil =>
      have hnil : v = [] := List.length_eq_zero_iff.mp (by simpa using hl)
      subst v
      simp only [OddBackPath] at hp
      subst z
      simpa [noSmallCheck] using hc
  | cons a w ih =>
      cases v with
      | nil => simp at hl
      | cons e v =>
          have hvs : ∀ b ∈ e :: v, 1 ≤ b := fun b hb => (hv b hb).1
          by_cases hcut : 3 ^ (w.length + 1) * (n + 1) ≤ 2 ^ (w.length + 1) * (x + 1)
          · have hb := oddBackPath_lower hvs hp
            rw [hl, List.length_cons] at hb
            have hh : 3 ^ (w.length + 1) * (n + 1) ≤ 3 ^ (w.length + 1) * (z + 1) :=
              hcut.trans hb
            have hn := Nat.le_of_mul_le_mul_left hh (by positivity)
            omega
          obtain ⟨y, hy, htail⟩ := hp
          have hx : x ≠ 0 := by intro h; rw [h, Nat.mul_zero] at hy; omega
          simp only [noSmallCheck, ite_eq_right hcut, ite_eq_right hx, List.all_eq_true] at hc
          have hev := hv e (by simp)
          have hi : e - 1 ∈ List.range 16 := List.mem_range.mpr (by omega)
          have heq : e - 1 + 1 = e := by omega
          have hallowed : e = a ∨ 0 < budget := by
            by_cases hea : e = a
            · exact Or.inl hea
            · right; simp only [edits, hea, ite_false] at hed; omega
          have hm : (2 ^ e * x - 1) % 3 = 0 := by omega
          have hm' : (2 ^ e * x - 1) / 3 = y := by omega
          have hs := hc (e - 1) hi
          rw [heq, ite_eq_left ⟨hallowed, hm⟩, hm'] at hs
          apply ih _ _ hs (by simpa using hl) (fun b hb => hv b (by simp [hb])) ?_ htail
          simp only [edits] at hed
          split_ifs at hed ⊢ <;> omega

def exceptionEntry (F c a b : ℕ) : Bool :=
  let n := 2 ^ (F + 1) * c - 1
  let num := 3 ^ (F + 3) * c + (2 ^ (a + 1) - 3)
  let den := 2 ^ (a + b + 1)
  let y := num / den
  if num % den = 0 ∧ Odd y ∧ n ≤ y then
    (List.range 5).all fun d => noSmallCheck n (tailBase (F - d) a b).reverse 3 y
  else true

def exceptionRow (f : ℕ) : Bool :=
  (List.range 8).all fun c => (List.range 16).all fun a =>
    (List.range 16).all fun b => exceptionEntry (f + 12) (c + 1) (a + 1) (b + 1)

end CollatzConjecture.ThreeEdit

namespace CollatzConjecture.ThreeEdit

theorem three_pow_growth (F : ℕ) (hF : 12 ≤ F) : (3 : ℕ) ^ (F + 3) ≤ 4 ^ F := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hF
  have hbase : (3 : ℕ) ^ 15 ≤ 4 ^ 12 := by decide
  have hg : (3 : ℕ) ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) _
  calc
    _ = 3 ^ 15 * 3 ^ k := by rw [show 12 + k + 3 = 15 + k by omega, pow_add]
    _ ≤ 4 ^ 12 * 4 ^ k := Nat.mul_le_mul hbase hg
    _ = _ := by rw [← pow_add]

theorem precision_lt_prefix {F a b c n y : ℕ} (hF : 12 ≤ F)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 0 < c)
    (hn : n + 1 = 2 ^ (F + 1) * c)
    (hw : AffineWord (tailBase F a b) n y) (hy : n ≤ y) : a + b + 1 < F := by
  have he := target_endpoint ha hn hw
  have hD : 2 ^ (a + 1) - 3 < 2 ^ (a + b + 1) := by
    have hlt : 2 ^ (a + 1) - 3 < 2 ^ (a + 1) := Nat.sub_lt (by positivity) (by decide)
    exact hlt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  by_contra h
  have hP : (2 : ℕ) ^ F ≤ 2 ^ (a + b + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h4 : (4 : ℕ) ^ F = 2 ^ F * 2 ^ F := by rw [← mul_pow]; rfl
  have hg := three_pow_growth F hF
  have hbound : 2 ^ (a + b + 1) * y < 2 ^ (a + b + 1) * (2 ^ F * c + 1) := by
    calc
      _ = 3 ^ (F + 3) * c + (2 ^ (a + 1) - 3) := he
      _ < 4 ^ F * c + 2 ^ (a + b + 1) :=
        Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right c hg) hD
      _ ≤ 2 ^ (a + b + 1) * (2 ^ F * c + 1) := by
        rw [h4]
        have hh := Nat.mul_le_mul_right (2 ^ F * c) hP
        nlinarith only [hh]
  have hsmall : y < 2 ^ F * c + 1 := Nat.lt_of_mul_lt_mul_left hbound
  have h2 : 2 ≤ (2 : ℕ) ^ F := by
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ F by omega)
  have hprod : 2 ≤ 2 ^ F * c := by nlinarith only [h2, hc]
  rw [pow_succ] at hn
  nlinarith only [hn, hprod, hsmall, hy]

theorem no_small_exception
    (hfinite : ∀ f : Fin 27, exceptionRow f.val = true)
    {F a b c n u y d : ℕ} {v : List ℕ}
    (hF : 12 ≤ F ∧ F < 39) (ha : 1 ≤ a ∧ a ≤ 16) (hb : 1 ≤ b ∧ b ≤ 16)
    (hc : 1 ≤ c ∧ c ≤ 8) (hd : d ≤ 4)
    (hn : n + 1 = 2 ^ (F + 1) * c) (hy : n ≤ y) (hyodd : Odd y)
    (ht : AffineWord (tailBase F a b) n y) (hv : AffineWord v u y)
    (hlen : v.length = F - d + 3) (hvb : ∀ e ∈ v, 1 ≤ e ∧ e ≤ 16)
    (hed : edits (tailBase (F - d) a b) v ≤ 3) : n ≤ u := by
  let f : Fin 27 := ⟨F - 12, by omega⟩
  have hf := hfinite f
  have hfe : f.val + 12 = F := by dsimp [f]; omega
  unfold exceptionRow at hf
  rw [hfe] at hf
  have hf1 := List.all_eq_true.mp hf (c - 1) (List.mem_range.mpr (by omega))
  have hf2 := List.all_eq_true.mp hf1 (a - 1) (List.mem_range.mpr (by omega))
  have hf3 := List.all_eq_true.mp hf2 (b - 1) (List.mem_range.mpr (by omega))
  have hce : c - 1 + 1 = c := by omega
  have hae : a - 1 + 1 = a := by omega
  have hbe : b - 1 + 1 = b := by omega
  rw [hce, hae, hbe] at hf3
  unfold exceptionEntry at hf3
  have hne : 2 ^ (F + 1) * c - 1 = n := by omega
  have hep := target_endpoint ha.1 hn ht
  have hmod : (3 ^ (F + 3) * c + (2 ^ (a + 1) - 3)) % 2 ^ (a + b + 1) = 0 := by
    rw [← hep]; exact Nat.mul_mod_right _ _
  have hydiv : (3 ^ (F + 3) * c + (2 ^ (a + 1) - 3)) / 2 ^ (a + b + 1) = y := by
    rw [← hep]; exact Nat.mul_div_right _ (by positivity)
  dsimp only at hf3
  rw [hne, hydiv, ite_eq_left ⟨hmod, hyodd, hy⟩] at hf3
  have hcheck := List.all_eq_true.mp hf3 d (List.mem_range.mpr (by omega))
  apply noSmallCheck_sound n (tailBase (F - d) a b).reverse 3 y hcheck
    (by simp [tailBase, hlen]) (by intro e he; exact hvb e (List.mem_reverse.mp he))
    ?_ (CollatzConjecture.ThreeEdit.AffineWord.oddBackPath hv)
  rw [edits_reverse (by simp [tailBase, hlen])]
  exact hed

theorem full_no_go
    (hfinite : ∀ a b : Fin 16, ∀ d : Fin 5,
      certificate (a.val + 1) (b.val + 1) d.val = true)
    (hexc : ∀ f : Fin 27, exceptionRow f.val = true)
    (F a b c n u y d : ℕ) (hF : 12 ≤ F)
    (ha : 1 ≤ a ∧ a ≤ 16) (hb : 1 ≤ b ∧ b ≤ 16) (hc : 0 < c) (hd : d ≤ 4)
    (hn : n + 1 = 2 ^ (F + 1) * c) (hy : n ≤ y) (hyodd : Odd y)
    (ht : AffineWord (tailBase F a b) n y) (hv : AffineWord v u y)
    (hlen : v.length = F - d + 3) (hvb : ∀ e ∈ v, 1 ≤ e ∧ e ≤ 16)
    (hed : edits (tailBase (F - d) a b) v ≤ 3) : n ≤ u := by
  let w := tailBase F a b
  have hwl : w.length = F + 3 := by simp [w, tailBase]
  have hws : w.sum = F + 2 + a + b := by simp [w, tailBase]; omega
  by_cases hcon : 2 ^ v.sum * 3 ^ d ≤ 2 ^ (F + 2 + a + b)
  · obtain ⟨z, hz⟩ := reference_path ha hb (by omega : d ≤ F) hn ht hv hlen
    obtain ⟨hd0, hveq⟩ := contractive_word_unique hfinite F a b d hF ha hb hd
      hlen hvb hed hz hcon
    have htf := affineWord_formula ht
    have hvf := affineWord_formula hv
    rw [hveq] at hvf
    have heq : 3 ^ (tailBase F a b).length * u = 3 ^ (tailBase F a b).length * n :=
      Nat.add_right_cancel (hvf.symm.trans htf)
    have hueq : u = n := Nat.mul_left_cancel (by positivity) heq
    omega
  · have hratio : 2 ^ w.sum < 2 ^ v.sum * 3 ^ d := by rw [hws]; omega
    have hnum : 3 ^ w.length ≤ wordNumerator w := by
      rw [hwl]
      exact (Nat.le_add_right _ _).trans_eq (target_numerator F a b ha.1).symm
    have hlen' : w.length = v.length + d := by rw [hwl, hlen]; omega
    by_cases hlarge : 39 ≤ F
    · have hcost : 2 ^ w.sum ≤ 3 ^ d * 2 ^ 35 * 2 ^ v.length := by
        have hsum : w.sum ≤ 35 + v.length := by rw [hws, hlen]; omega
        have hp : 2 ^ w.sum ≤ 2 ^ 35 * 2 ^ v.length := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by decide) hsum
        have hm : 2 ^ 35 * 2 ^ v.length ≤ 3 ^ d * (2 ^ 35 * 2 ^ v.length) :=
          Nat.le_mul_of_pos_left _ (by positivity)
        exact hp.trans (by simpa [Nat.mul_assoc] using hm)
      have hC : 9 * 2 ^ 35 ≤ n + 1 := by
        rw [hn]
        have hfirst : 9 * (2 : ℕ) ^ 35 ≤ 2 ^ 40 := by decide
        have hpow : (2 : ℕ) ^ 40 ≤ 2 ^ (F + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact hfirst.trans (hpow.trans (Nat.le_mul_of_pos_right _ hc))
      exact (expanding_visitor_large ht hv (fun e he => (hvb e he).1) hlen'
        hnum hd hratio hcost hC).le
    · by_cases hc9 : 9 ≤ c
      · have hprec := precision_lt_prefix hF ha.1 hb.1 hc hn ht hy
        have hp : a + b + 1 ≤ v.length := by rw [hlen]; omega
        have hcost : 2 ^ w.sum ≤ 3 ^ d * 2 ^ (F + 1) * 2 ^ v.length := by
          have hs : w.sum = (F + 1) + (a + b + 1) := by rw [hws]; omega
          rw [hs, pow_add]
          have hh := Nat.mul_le_mul_left (2 ^ (F + 1))
            (Nat.pow_le_pow_right (n := 2) (by decide) hp)
          have hm : 2 ^ (F + 1) * 2 ^ v.length ≤ 3 ^ d * (2 ^ (F + 1) * 2 ^ v.length) :=
            Nat.le_mul_of_pos_left _ (by positivity)
          exact hh.trans (by simpa [Nat.mul_assoc] using hm)
        have hC : 9 * 2 ^ (F + 1) ≤ n + 1 := by
          rw [hn]
          exact Nat.mul_le_mul_right (2 ^ (F + 1)) hc9 |>.trans_eq (Nat.mul_comm _ _)
        exact (expanding_visitor_large ht hv (fun e he => (hvb e he).1) hlen'
          hnum hd hratio hcost hC).le
      · exact no_small_exception hexc ⟨hF, by omega⟩ ha hb ⟨by omega, by omega⟩ hd
          hn hy hyodd ht hv hlen hvb hed

end CollatzConjecture.ThreeEdit
