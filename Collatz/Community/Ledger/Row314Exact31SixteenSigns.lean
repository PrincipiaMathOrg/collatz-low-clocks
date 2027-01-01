import Collatz.Community.Ledger.Row314Exact31PriceDispatch

namespace CollatzConjecture.Row314Exact31SixteenSigns
open Row314Exact31ThirdCharge (buyer lower upper)
open Row314Exact31PriceDispatch (positive compatible Chart)
open Row314Exact62FourReadings (sign_iff)
set_option maxHeartbeats 1200000

abbrev seen (t r : ℕ) :=
  Row314CofactorCharge.reading 4036138705162619529490 39 21 r 4 0 (buyer t)

theorem read16 (t r : ℕ) : seen t r ↔ ∃ j : ℕ, t = r+16*j := by
  simpa only [seen,buyer,Row314CofactorCharge.stride,pow_zero,mul_one,
    show (2 : ℕ)^39 * 3^21 = 5750639988671212683264 by norm_num,
    show (2 : ℕ)^4 = 16 by norm_num] using
    Row314CofactorCharge.decode 4036138705162619529490 39 21 t r 4 0

private theorem rule (x a w : ℕ) (eqn : x+1=2^a*w) (odd : w%2=1) :
    positive x = decide ((3^a*w)%4=3) := by
  classical
  simp only [positive, eqn, sign_iff a w odd]

def known : ℕ → Option Bool × Option Bool

  | 0 => (some false, some false)

  | 1 => (some true, some true)

  | 2 => (some true, some true)

  | 3 => (some false, some true)

  | 4 => (none, some false)

  | 5 => (some true, some false)

  | 6 => (some false, some true)

  | 7 => (some false, none)

  | 8 => (some true, some false)

  | 9 => (some true, some true)

  | 10 => (some true, some true)

  | 11 => (some false, some false)

  | 12 => (none, some false)

  | 13 => (some true, some false)

  | 14 => (some false, some true)

  | 15 => (some false, none)

  | _ => (none, none)

private theorem lower0 (j : ℕ) : positive (lower (0+16*j)) = false := by
  rw [rule _ 2 (108379915400817+2470693585135788*j) (by unfold lower; ring) (by omega)]
  have rem : (3^2*(108379915400817+2470693585135788*j))%4 = 1 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem upper0 (j : ℕ) : positive (upper (0+16*j)) = false := by
  rw [rule _ 0 (11705030863287873+266834907194665104*j) (by unfold upper; ring) (by omega)]
  have rem : (3^0*(11705030863287873+266834907194665104*j))%4 = 1 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem lower1 (j : ℕ) : positive (lower (1+16*j)) = true := by
  rw [rule _ 0 (1051193057887215+9882774340543152*j) (by unfold lower; ring) (by omega)]
  have rem : (3^0*(1051193057887215+9882774340543152*j))%4 = 3 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem upper1 (j : ℕ) : positive (upper (1+16*j)) = true := by
  rw [rule _ 1 (14191106281477221+133417453597332552*j) (by unfold upper; ring) (by omega)]
  have rem : (3^1*(14191106281477221+133417453597332552*j))%4 = 3 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem lower2 (j : ℕ) : positive (lower (2+16*j)) = true := by
  rw [rule _ 1 (834433227085581+4941387170271576*j) (by unfold lower; ring) (by omega)]
  have rem : (3^1*(834433227085581+4941387170271576*j))%4 = 3 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem upper2 (j : ℕ) : positive (upper (2+16*j)) = true := by
  rw [rule _ 0 (45059394262621011+266834907194665104*j) (by unfold upper; ring) (by omega)]
  have rem : (3^0*(45059394262621011+266834907194665104*j))%4 = 3 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem lower3 (j : ℕ) : positive (lower (3+16*j)) = false := by
  rw [rule _ 0 (2286539850455109+9882774340543152*j) (by unfold lower; ring) (by omega)]
  have rem : (3^0*(2286539850455109+9882774340543152*j))%4 = 1 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem upper3 (j : ℕ) : positive (upper (3+16*j)) = true := by
  rw [rule _ 2 (15434143990571895+66708726798666276*j) (by unfold upper; ring) (by omega)]
  have rem : (3^2*(15434143990571895+66708726798666276*j))%4 = 3 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem upper4 (j : ℕ) : positive (upper (4+16*j)) = false := by
  rw [rule _ 0 (78413757661954149+266834907194665104*j) (by unfold upper; ring) (by omega)]
  have rem : (3^0*(78413757661954149+266834907194665104*j))%4 = 1 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem lower5 (j : ℕ) : positive (lower (5+16*j)) = true := by
  rw [rule _ 0 (3521886643023003+9882774340543152*j) (by unfold lower; ring) (by omega)]
  have rem : (3^0*(3521886643023003+9882774340543152*j))%4 = 3 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem upper5 (j : ℕ) : positive (upper (5+16*j)) = false := by
  rw [rule _ 1 (47545469680810359+133417453597332552*j) (by unfold upper; ring) (by omega)]
  have rem : (3^1*(47545469680810359+133417453597332552*j))%4 = 1 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem lower6 (j : ℕ) : positive (lower (6+16*j)) = false := by
  rw [rule _ 1 (2069780019653475+4941387170271576*j) (by unfold lower; ring) (by omega)]
  have rem : (3^1*(2069780019653475+4941387170271576*j))%4 = 1 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem upper6 (j : ℕ) : positive (upper (6+16*j)) = true := by
  rw [rule _ 0 (111768121061287287+266834907194665104*j) (by unfold upper; ring) (by omega)]
  have rem : (3^0*(111768121061287287+266834907194665104*j))%4 = 3 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem lower7 (j : ℕ) : positive (lower (7+16*j)) = false := by
  rw [rule _ 0 (4757233435590897+9882774340543152*j) (by unfold lower; ring) (by omega)]
  have rem : (3^0*(4757233435590897+9882774340543152*j))%4 = 1 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem lower8 (j : ℕ) : positive (lower (8+16*j)) = true := by
  rw [rule _ 2 (1343726707968711+2470693585135788*j) (by unfold lower; ring) (by omega)]
  have rem : (3^2*(1343726707968711+2470693585135788*j))%4 = 3 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem upper8 (j : ℕ) : positive (upper (8+16*j)) = false := by
  rw [rule _ 0 (145122484460620425+266834907194665104*j) (by unfold upper; ring) (by omega)]
  have rem : (3^0*(145122484460620425+266834907194665104*j))%4 = 1 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem lower9 (j : ℕ) : positive (lower (9+16*j)) = true := by
  rw [rule _ 0 (5992580228158791+9882774340543152*j) (by unfold lower; ring) (by omega)]
  have rem : (3^0*(5992580228158791+9882774340543152*j))%4 = 3 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem upper9 (j : ℕ) : positive (upper (9+16*j)) = true := by
  rw [rule _ 1 (80899833080143497+133417453597332552*j) (by unfold upper; ring) (by omega)]
  have rem : (3^1*(80899833080143497+133417453597332552*j))%4 = 3 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem lower10 (j : ℕ) : positive (lower (10+16*j)) = true := by
  rw [rule _ 1 (3305126812221369+4941387170271576*j) (by unfold lower; ring) (by omega)]
  have rem : (3^1*(3305126812221369+4941387170271576*j))%4 = 3 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem upper10 (j : ℕ) : positive (upper (10+16*j)) = true := by
  rw [rule _ 0 (178476847859953563+266834907194665104*j) (by unfold upper; ring) (by omega)]
  have rem : (3^0*(178476847859953563+266834907194665104*j))%4 = 3 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem lower11 (j : ℕ) : positive (lower (11+16*j)) = false := by
  rw [rule _ 0 (7227927020726685+9882774340543152*j) (by unfold lower; ring) (by omega)]
  have rem : (3^0*(7227927020726685+9882774340543152*j))%4 = 1 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem upper11 (j : ℕ) : positive (upper (11+16*j)) = false := by
  rw [rule _ 2 (48788507389905033+66708726798666276*j) (by unfold upper; ring) (by omega)]
  have rem : (3^2*(48788507389905033+66708726798666276*j))%4 = 1 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem upper12 (j : ℕ) : positive (upper (12+16*j)) = false := by
  rw [rule _ 0 (211831211259286701+266834907194665104*j) (by unfold upper; ring) (by omega)]
  have rem : (3^0*(211831211259286701+266834907194665104*j))%4 = 1 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem lower13 (j : ℕ) : positive (lower (13+16*j)) = true := by
  rw [rule _ 0 (8463273813294579+9882774340543152*j) (by unfold lower; ring) (by omega)]
  have rem : (3^0*(8463273813294579+9882774340543152*j))%4 = 3 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem upper13 (j : ℕ) : positive (upper (13+16*j)) = false := by
  rw [rule _ 1 (114254196479476635+133417453597332552*j) (by unfold upper; ring) (by omega)]
  have rem : (3^1*(114254196479476635+133417453597332552*j))%4 = 1 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem lower14 (j : ℕ) : positive (lower (14+16*j)) = false := by
  rw [rule _ 1 (4540473604789263+4941387170271576*j) (by unfold lower; ring) (by omega)]
  have rem : (3^1*(4540473604789263+4941387170271576*j))%4 = 1 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem upper14 (j : ℕ) : positive (upper (14+16*j)) = true := by
  rw [rule _ 0 (245185574658619839+266834907194665104*j) (by unfold upper; ring) (by omega)]
  have rem : (3^0*(245185574658619839+266834907194665104*j))%4 = 3 := by norm_num <;> omega
  rw [rem] <;> decide

private theorem lower15 (j : ℕ) : positive (lower (15+16*j)) = false := by
  rw [rule _ 0 (9698620605862473+9882774340543152*j) (by unfold lower; ring) (by omega)]
  have rem : (3^0*(9698620605862473+9882774340543152*j))%4 = 1 := by norm_num <;> omega
  rw [rem] <;> decide

def resolve (known : Option Bool) (read : Unit → Bool) : Bool :=
  match known with
  | some b => b
  | none => read ()

noncomputable def signs (t r : ℕ) : Bool × Bool :=
  (resolve (known r).1 (fun _ => positive (lower t)),
   resolve (known r).2 (fun _ => positive (upper t)))

theorem compression {t r : ℕ} (small : r < 16) (reading : seen t r) :
    signs t r = (positive (lower t), positive (upper t)) := by
  obtain ⟨j,rfl⟩ := (read16 t r).mp reading
  interval_cases r <;> simp only [signs,known,resolve,lower0,upper0,lower1,upper1,lower2,upper2,lower3,upper3,upper4,lower5,upper5,lower6,upper6,lower7,lower8,upper8,lower9,upper9,lower10,upper10,lower11,upper11,upper12,lower13,upper13,lower14,upper14,lower15]

/-- The two prices and clock paths of the selected chart discharge the original buyer. -/
theorem funded {t r : ℕ} (small : r < 16) (reading : seen t r)
    {lo hi : Row314Exact31PriceDispatch.Move} (chart : Chart t lo hi)
    (ls : compatible lo (signs t r).1) (us : compatible hi (signs t r).2)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer t)) :
    ThreeLowPairRank.Q P (buyer t) := by
  rw [compression small reading] at ls us
  exact Row314Exact31ChargeBuyer.original_of_witness t
    (Row314Exact31PriceDispatch.witness chart ls us) inv prior

#print axioms read16
#print axioms compression
#print axioms funded
end CollatzConjecture.Row314Exact31SixteenSigns
