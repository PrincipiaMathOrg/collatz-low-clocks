import Mathlib.Tactic

/-
15 n=24 receiver variants: word certificates.

Words from REPORT_RECVAR §2 (table arithmetic in
ReceiverVariants15.lean).  Each word has length 24, odd count 19,
prefix OEOO, and safety min-ratio 3/4: every prefix satisfies
3^(o_i)/2^i ≥ 3/4, i.e. cleared `3 * 2^i ≤ 4 * 3^(o_i)`, with
equality at i=2.  Bridge C values (integral, §1 formula) listed.
Small(c) clocks/guard and oor interfaces remain explicit
hypotheses in the Paid splice; not formalized here.
-/

namespace ReceiverVariantsWords

def words : List String :=
  ["OEOOOOOOOOOOOOOOOEOEEOEO",
   "OEOOOOOOOOOOOOOOOOEEOOEE",
   "OEOOOOOOOOOOOOOEOOEOOOEE",
   "OEOOOOOOOOOOOEOOOOEOOOEE",
   "OEOOOEOOOOOOOOOOOOEOOOEE",
   "OEOOEOOOOOOOOOOOOOEOOOEE",
   "OEOOOOOOOOOOOOOOEOEOOOEE",
   "OEOOOOOOOEOOOOOOOOEOOOEE",
   "OEOOOOOOOOEOOOOOOOEOOOEE",
   "OEOOOOOOOOOEOOOOOOEOOOEE",
   "OEOOOOOOOOOOOOEOOOEOOOEE",
   "OEOOOOEOOOOOOOOOOOEOOOEE",
   "OEOOOOOOOOOOEOOOOOEOOOEE",
   "OEOOOOOEOOOOOOOOOOEOOOEE",
   "OEOOOOOOEOOOOOOOOOEOOOEE"]

/-- Bridge constants C (3^19 v - 2^30 k = C), in table order. -/
def bridgeC : List ℤ :=
  [-7312137, -7303945, -7310089, -7317769, -7658239,
   -7835386, -7308041, -7373929, -7350601, -7335049,
   -7313161, -7540141, -7324681, -7461409, -7408921]

theorem words_length : words.length = 15 := by decide

theorem bridgeC_length : bridgeC.length = 15 := by decide

/-- Every word: length 24, 19 odds, 5 evens. -/
theorem word_shape :
    words.all (fun w => w.length == 24 &&
      (w.toList.filter (· == 'O')).length == 19 &&
      (w.toList.filter (· == 'E')).length == 5) = true := by
  decide

/-- Safety: every prefix ratio ≥ 3/4, cleared integer form.
Prefixes enumerated via zipIdx on the character list with running
odd count computed from `List.take`. -/
def prefixSafe (w : String) : Bool :=
  (List.range w.length).all fun i =>
    let pref := w.toList.take (i + 1)
    let o := (pref.filter (· == 'O')).length
    3 * 2 ^ (i + 1) ≤ 4 * 3 ^ o

theorem safety_all : words.all prefixSafe = true := by
  decide

/-- Safety threshold exceeds the oor requirement 4/9: 3/4 > 4/9. -/
theorem safety_gt_requirement : 4 * 4 < 3 * 9 := by norm_num

/-- Slope α = 2^30/3^19 < 1, cleared. -/
theorem alpha_lt_one : 2 ^ 30 < 3 ^ 19 := by norm_num

/-- Bridge relation cleared form is consistent: C values are
negative with |C| < 3^19, so v = (2^30 k + C)/3^19 < k for k ≥ 1
whenever integral (since 2^30 < 3^19). -/
theorem bridgeC_bounds :
    bridgeC.all (fun c => decide (-(3 ^ 19 : ℤ) < c ∧ c < 0)) = true := by
  decide

end ReceiverVariantsWords
