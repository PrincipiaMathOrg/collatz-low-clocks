import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Row314ExtremalPowerHit

abbrev buyer (t : ℕ) : ℕ := 82 + 576*t

private theorem translate {j a A p : ℕ} (atBase : shortcutStep^[j] a=A)
    (slope : shortcutSlope j a=p) (u : ℕ) :
    shortcutStep^[j] (a+2^j*u)=A+p*u := by
  rw [shortcutIterate_add_pow,atBase,slope]

private theorem power_one (s : ℕ) : shortcutStep^[s] (2^s)=1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have ev : Even (2^(s+1) : ℕ) := ⟨2^s,by rw [pow_succ]; omega⟩
    have first : shortcutStep (2^(s+1))=2^s := by
      rw [shortcutStep,ite_eq_left ev,pow_succ]
      omega
    rw [Function.iterate_succ_apply,first,ih]

private theorem finish {j s x : ℕ} (hit : shortcutStep^[j] x=2^s) :
    shortcutStep^[s+j] x=1 := by
  rw [Function.iterate_add_apply,hit,power_one]

theorem tile35 (v : ℕ) :
    shortcutStep^[16] (buyer (35+1024*v))=2027+59049*v ∧
    shortcutStep^[16] (9*buyer (35+1024*v)-1)=2027+59049*v := by
  have lo := translate (j:=16) (a:=20242) (A:=2027) (p:=6561)
    (by decide) (by decide) (9*v)
  have hi := translate (j:=16) (a:=182177) (A:=2027) (p:=729)
    (by decide) (by decide) (81*v)
  have addr : buyer (35+1024*v)=20242+2^16*(9*v) := by unfold buyer; omega
  have up : 9*buyer (35+1024*v)-1=182177+2^16*(81*v) := by unfold buyer; omega
  constructor
  · rw [addr,lo]
    omega
  · rw [up,hi]
    omega

private theorem from35 (t s : ℕ)
    (key : 6561*buyer t+33710=(2^s)*65536) :
    shortcutStep^[s+16] (buyer t)=1 ∧ shortcutStep^[s+16] (9*buyer t-1)=1 := by
  unfold buyer at key
  have reduced : 59049*t+8933=1024*2^s := by omega
  have witness : t+1024*(23585*t+3568)=35+1024*(409*2^s) := by
    calc
      t+1024*(23585*t+3568) = 35+409*(59049*t+8933) := by ring
      _ = 35+1024*(409*2^s) := by rw [reduced]; ring
  have rem : t % 1024 = 35 := by
    simpa [Nat.add_mod] using congrArg (fun n : ℕ => n % 1024) witness
  let v := t/1024
  have addr : t=35+1024*v := by dsimp [v]; omega
  have powAt : 2027+59049*v=2^s := by omega
  obtain ⟨lo,hi⟩ := tile35 v
  rw [← addr,powAt] at lo hi
  exact ⟨finish lo,finish hi⟩

theorem tile89 (v : ℕ) :
    shortcutStep^[16] (buyer (89+1024*v))=5141+59049*v ∧
    shortcutStep^[16] (9*buyer (89+1024*v)-1)=5141+59049*v := by
  have lo := translate (j:=16) (a:=51346) (A:=5141) (p:=6561)
    (by decide) (by decide) (9*v)
  have hi := translate (j:=16) (a:=462113) (A:=5141) (p:=729)
    (by decide) (by decide) (81*v)
  have addr : buyer (89+1024*v)=51346+2^16*(9*v) := by unfold buyer; omega
  have up : 9*buyer (89+1024*v)-1=462113+2^16*(81*v) := by unfold buyer; omega
  constructor
  · rw [addr,lo]
    omega
  · rw [up,hi]
    omega

private theorem from89 (t s : ℕ)
    (key : 6561*buyer t+39470=(2^s)*65536) :
    shortcutStep^[s+16] (buyer t)=1 ∧ shortcutStep^[s+16] (9*buyer t-1)=1 := by
  unfold buyer at key
  have reduced : 59049*t+9023=1024*2^s := by omega
  have witness : t+1024*(23585*t+3604)=89+1024*(409*2^s) := by
    calc
      t+1024*(23585*t+3604) = 89+409*(59049*t+9023) := by ring
      _ = 89+1024*(409*2^s) := by rw [reduced]; ring
  have rem : t % 1024 = 89 := by
    simpa [Nat.add_mod] using congrArg (fun n : ℕ => n % 1024) witness
  let v := t/1024
  have addr : t=89+1024*v := by dsimp [v]; omega
  have powAt : 5141+59049*v=2^s := by omega
  obtain ⟨lo,hi⟩ := tile89 v
  rw [← addr,powAt] at lo hi
  exact ⟨finish lo,finish hi⟩

theorem tile1801 (v : ℕ) :
    shortcutStep^[17] (buyer (1801+2048*v))=51932+59049*v ∧
    shortcutStep^[17] (9*buyer (1801+2048*v)-1)=51932+59049*v := by
  have lo := translate (j:=17) (a:=1037458) (A:=51932) (p:=6561)
    (by decide) (by decide) (9*v)
  have hi := translate (j:=17) (a:=9337121) (A:=51932) (p:=729)
    (by decide) (by decide) (81*v)
  have addr : buyer (1801+2048*v)=1037458+2^17*(9*v) := by unfold buyer; omega
  have up : 9*buyer (1801+2048*v)-1=9337121+2^17*(81*v) := by unfold buyer; omega
  constructor
  · rw [addr,lo]
    omega
  · rw [up,hi]
    omega

private theorem from1801 (t s : ℕ)
    (key : 6561*buyer t+69166=(2^s)*131072) :
    shortcutStep^[s+17] (buyer t)=1 ∧ shortcutStep^[s+17] (9*buyer t-1)=1 := by
  unfold buyer at key
  have reduced : 59049*t+9487=2048*2^s := by omega
  have witness : t+2048*(41317*t+6639)=1801+2048*(1433*2^s) := by
    calc
      t+2048*(41317*t+6639) = 1801+1433*(59049*t+9487) := by ring
      _ = 1801+2048*(1433*2^s) := by rw [reduced]; ring
  have rem : t % 2048 = 1801 := by
    simpa [Nat.add_mod] using congrArg (fun n : ℕ => n % 2048) witness
  let v := t/2048
  have addr : t=1801+2048*v := by dsimp [v]; omega
  have powAt : 51932+59049*v=2^s := by omega
  obtain ⟨lo,hi⟩ := tile1801 v
  rw [← addr,powAt] at lo hi
  exact ⟨finish lo,finish hi⟩

/-- A power at one of the three displayed affine degrees gives a literal common hit
to 1 at the claimed shortcut clock, on the original height-one buyer. -/
theorem power_hit {t k : ℕ}
    (test : 6561*buyer t+33710=2^k ∨ 6561*buyer t+39470=2^k ∨
      6561*buyer t+69166=2^k) :
    shortcutStep^[k] (buyer t)=1 ∧ shortcutStep^[k] (9*buyer t-1)=1 ∧
      k=(buyer t).log2+13 := by
  obtain ⟨o,small,exactKey⟩ : ∃ o : ℕ, o≤69166 ∧ 6561*buyer t+o=2^k := by
    rcases test with h | h | h
    · exact ⟨33710,by decide,h⟩
    · exact ⟨39470,by decide,h⟩
    · exact ⟨69166,by decide,h⟩
  have positive : 82≤buyer t := by unfold buyer; omega
  have big : 17≤k := by
    by_contra! hk
    have p : (2:ℕ)^k ≤ 2^16 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have split13 : 2^k=(2^(k-13))*8192 := by
    calc
      2^k=2^((k-13)+13) := by congr 1; omega
      _=(2^(k-13))*8192 := by rw [pow_add, show (2:ℕ)^13=8192 by decide]
  have lower : 2^(k-13)≤buyer t := by omega
  have upper : buyer t < 2^((k-13)+1) := by rw [pow_succ]; omega
  have nz : buyer t≠0 := by omega
  have left := (Nat.le_log2 nz).mpr lower
  have right := (Nat.log2_lt nz).mpr upper
  have clock : k=(buyer t).log2+13 := by omega
  have hits : shortcutStep^[k] (buyer t)=1 ∧ shortcutStep^[k] (9*buyer t-1)=1 := by
    rcases test with h | h | h
    · have eq : k = (k-16)+16 := by omega
      have p : 2^k=2^(k-16)*65536 := by conv_lhs => rw [eq,pow_add, show (2:ℕ)^16=65536 by decide]
      simpa only [← eq] using from35 t (k-16) (h.trans p)
    · have eq : k = (k-16)+16 := by omega
      have p : 2^k=2^(k-16)*65536 := by conv_lhs => rw [eq,pow_add, show (2:ℕ)^16=65536 by decide]
      simpa only [← eq] using from89 t (k-16) (h.trans p)
    · have eq : k = (k-17)+17 := by omega
      have p : 2^k=2^(k-17)*131072 := by conv_lhs => rw [eq,pow_add, show (2:ℕ)^17=131072 by decide]
      simpa only [← eq] using from1801 t (k-17) (h.trans p)
  exact ⟨hits.1,hits.2,clock⟩

#print axioms tile35
#print axioms tile89
#print axioms tile1801
#print axioms power_hit
end CollatzConjecture.Row314ExtremalPowerHit
