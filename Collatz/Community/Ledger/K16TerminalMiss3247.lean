import Collatz.Community.Ledger.Row314CompFiveGraph
import Collatz.Community.Ledger.K16OwnerPick3247
import Collatz.Community.Ledger.Row314CostedPointed

/-! # k16 terminal miss: node 3247 terminals miss the buyer row

Part lean-eb13168db166, terminal conclusion. `pick` on both k16 owner
lines selects node 3247 (landed `K16OwnerPick3247`). Here the 78 Used
terminal forms of node 3247 are reflected into a computable list
`formsFuel`; kernel checking shows every form, at either owner-line
parameter, misses the buyer residue `34893586` mod `37748736`, while
every buyer `2220226801426 + 2229025112064 * t` lies on that residue.
Hence `¬ Row314CostedPointed.terminal h c` on both owner lines. -/

namespace CollatzConjecture.K16TerminalMiss3247

open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header)
open Row314AffineTerminals (Terminal)
open ThreeHeightSixGateCertificates (Form value)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

/-- Compose a child terminal form (in the rebased child parameter)
back to a form in the parent parameter. -/
def compose (d g f : Form) : Form :=
  ⟨f.constant + f.slope * offset d g, f.slope * stride d g⟩

theorem value_compose (d g f : Form) (u : ℕ) :
    value (compose d g f) u = value f (offset d g + stride d g * u) := by
  unfold compose value
  ring

/-- Computable list of Used terminal forms of node `i`, by recursion on
fuel (dependencies have smaller indices in the checked book). -/
def formsFuel : ℕ → ℕ → List Form
  | 0, _ => []
  | fuel + 1, i =>
    match book.get i with
    | none => []
    | some n =>
      n.edges.flatMap fun e =>
        match e.prior with
        | none => [e.gate.form]
        | some k =>
          match (n.claims header)[k]? with
          | none => []
          | some d =>
            n.deps.flatMap fun j =>
              match header j with
              | some d' =>
                if d'.form = d.form ∧ d'.fee = d.fee then
                  (formsFuel fuel j).map (compose d.form e.gate.form)
                else []
              | none => []

theorem mem_formsFuel_of_terminal :
    ∀ {fuel i u c}, i < fuel → Terminal book.get header i u c →
      ∃ f ∈ formsFuel fuel i, c = value f u := by
  intro fuel i u c
  induction fuel generalizing i u c with
  | zero => intro h; omega
  | succ fuel ih =>
    intro _ hterm
    cases hterm with
    | primitive hit mem bare =>
      refine ⟨_, ?_, rfl⟩
      unfold formsFuel
      rw [hit]
      simp only [List.mem_flatMap]
      exact ⟨_, mem, by rw [bare]; simp⟩
    | @via i u n e k d j c hit mem ref dep member index below =>
      have valid := book.valid i n hit
      simp only [Nat.zero_add] at valid
      have depsAll := valid.2.1
      have jlt : j < i := by
        have := List.all_eq_true.mp depsAll j member
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
      obtain ⟨f, hfmem, hfc⟩ := ih (by omega) below
      refine ⟨compose d.form e.gate.form f, ?_, ?_⟩
      · unfold formsFuel
        rw [hit]
        simp only [List.mem_flatMap]
        refine ⟨e, mem, ?_⟩
        rw [ref]
        dsimp only
        rw [dep]
        simp only [List.mem_flatMap]
        refine ⟨j, member, ?_⟩
        rw [index]
        show compose d.form e.gate.form f ∈
          if d.form = d.form ∧ d.fee = d.fee then
            (formsFuel fuel j).map (compose d.form e.gate.form)
          else []
        rw [if_pos (⟨rfl, rfl⟩ : d.form = d.form ∧ d.fee = d.fee)]
        exact List.mem_map.mpr ⟨f, hfmem, rfl⟩
      · rw [value_compose, hfc]

set_option maxRecDepth 100000 in
theorem forms_length : (formsFuel 3248 3247).length = 78 := by decide +kernel

set_option maxRecDepth 100000 in
theorem check_line1 :
    (formsFuel 3248 3247).all (fun f =>
      decide ((value f 471545) % 37748736 ≠ 34893586 ∧
        (f.slope * 6291456) % 37748736 = 0)) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem check_line2 :
    (formsFuel 3248 3247).all (fun f =>
      decide ((value f 15020537) % 37748736 ≠ 34893586 ∧
        (f.slope * 50331648) % 37748736 = 0)) = true := by decide +kernel

private theorem miss_of_check {pa pb s t : ℕ}
    (check : (formsFuel 3248 3247).all (fun f =>
      decide ((value f pa) % 37748736 ≠ 34893586 ∧
        (f.slope * pb) % 37748736 = 0)) = true)
    (hused : Used 3247 (pa + pb * s) (2220226801426 + 2229025112064 * t)) :
    False := by
  obtain ⟨f, hfmem, hfc⟩ :=
    mem_formsFuel_of_terminal (fuel := 3248) (by norm_num) hused
  have hf := List.all_eq_true.mp check f hfmem
  simp only [decide_eq_true_eq] at hf
  obtain ⟨hne, hslope⟩ := hf
  have hbuyer : (2220226801426 + 2229025112064 * t) % 37748736 = 34893586 := by
    have e : 2220226801426 + 2229025112064 * t
        = 34893586 + 37748736 * (58815 + 59049 * t) := by ring
    rw [e, Nat.add_mul_mod_self_left]
  have hc : (2220226801426 + 2229025112064 * t) % 37748736
      = (value f pa) % 37748736 := by
    rw [hfc]
    have e : value f (pa + pb * s) = value f pa + (f.slope * pb) * s := by
      unfold value; ring
    rw [e]
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hslope
    rw [hk]
    have e2 : value f pa + (37748736 * k) * s
        = value f pa + 37748736 * (k * s) := by ring
    rw [e2, Nat.add_mul_mod_self_left]
  exact hne (hc.symm.trans hbuyer)

theorem not_terminal_line1 (s t : ℕ) :
    ¬ Row314CostedPointed.terminal (305561767 + 4076863488 * s)
      (2220226801426 + 2229025112064 * t) := by
  rintro ⟨z, hpick, hused, -⟩
  obtain ⟨z', hpick', hindex, hparam⟩ :=
    K16OwnerPick3247.pick_owner_parameter s
  have hz : z = z' := Option.some.inj (hpick.symm.trans hpick')
  subst hz
  rw [hindex, hparam] at hused
  exact miss_of_check check_line1 hused

theorem not_terminal_line2 (u t : ℕ) :
    ¬ Row314CostedPointed.terminal (9733308583 + 32614907904 * u)
      (2220226801426 + 2229025112064 * t) := by
  rintro ⟨z, hpick, hused, -⟩
  obtain ⟨z', hpick', hindex, hparam⟩ :=
    K16OwnerPick3247.pick_owner_parameter_second u
  have hz : z = z' := Option.some.inj (hpick.symm.trans hpick')
  subst hz
  rw [hindex, hparam] at hused
  exact miss_of_check check_line2 hused

#print axioms not_terminal_line1
#print axioms not_terminal_line2

end CollatzConjecture.K16TerminalMiss3247
