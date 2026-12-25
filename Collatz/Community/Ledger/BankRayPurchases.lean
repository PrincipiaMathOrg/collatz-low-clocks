import Collatz.Community.Ledger.BankRayCoordinate

namespace CollatzConjecture.BankRayPurchases
open BankOriginalPurchases BankRayCoordinate BankWordTransport BankExitWords WalletFivePolePurchases
open Row314PrepaidFrontier (old)
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

theorem ray (k : ℕ) : Sound k k (3^k-2^k) := by
  induction k with
  | zero =>
    intro b d eq
    simpa using eq.symm
  | succ k ih =>
    have H := join ih oddStep
    have le : 2^k ≤ 3^k := Nat.pow_le_pow_left (by decide) k
    rw [show 2^1*(3^k-2^k)+3^k*1 = 3^(k+1)-2^(k+1) by
      rw [pow_succ 3,pow_succ 2 k]; norm_num; omega] at H
    exact H

theorem price (i : Fin 5) (t n : ℕ) (hn : n=15 ∨ n=14) :
    let f := families i
    num f (phase f n t) ≤ den f (phase f n t) n := by
  let f := families i
  let b := phase f n 0
  have base : num f b ≤ den f b n := (allCerts i 0 n hn).price
  change num f (b+t) ≤ den f (b+t) n
  have e : num f (b+t) = 2^t*num f b := by
    rw [N f (b+t),N f b,pow_add]; ring
  have d : den f (b+t) n = 3^t*den f b n := by
    rw [D f (b+t),D f b,← add_assoc f.w b t,pow_add 3 (f.w+b)]; ring
  rw [e,d]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) t) base

theorem check : ∀ i : Fin 5, ∀ j : Fin 2,
    let f := families i
    let n := 14+j.val
    f.c+2^f.h+6*3^f.w = 9*f.a ∧
    common f + 3^f.w*(2^14*(2^23+4000000000)+3^n*1930) <
      3000000*(3^f.w*3^(n+5)) := by decide +kernel

theorem ratio (i : Fin 5) (k n a : ℕ) (hn : n=15 ∨ n=14) (ha : a ≤ 4000000000) :
    let f := families i
    lo f k n a < 3000000 * den f k n := by
  let f := families i
  have bound : common f + 3^f.w*(2^14*(2^23+4000000000)+3^n*1930) <
      3000000*(3^f.w*3^(n+5)) := by
    rcases hn with rfl | rfl
    · exact (check i 1).2
    · exact (check i 0).2
  change lo f k n a < 3000000 * den f k n
  rw [lower f k n a (data i).1,D,pow_add 3 f.w k]
  calc
    _ ≤ 3^k*common f + 3^f.w*3^k*(2^14*(2^23+4000000000)+3^n*1930) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) k))
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.mul_le_mul_left _ (Nat.add_le_add_left ha _)) _))
    _ = 3^k*(common f + 3^f.w*(2^14*(2^23+4000000000)+3^n*1930)) := by ring
    _ < 3^k*(3000000*(3^f.w*3^(n+5))) := Nat.mul_lt_mul_of_pos_left bound (by positivity)
    _ = _ := by ring

theorem relation (i : Fin 5) (k n : ℕ) (hn : n=15 ∨ n=14) :
    let f := families i
    hi f k n 0 + num f k = 9*lo f k n 0 + den f k n := by
  let f := families i
  have h : f.c+2^f.h+6*3^f.w = 9*f.a := (check i 0).1
  have u : 3^k-2^k+2^k=3^k := Nat.sub_add_cancel (Nat.pow_le_pow_left (by decide) k)
  change hi f k n 0 + num f k = 9*lo f k n 0 + den f k n
  rcases hn with rfl | rfl <;>
    unfold hi lo num clock den offset <;>
    simp only [pow_add,pow_one] <;>
    linear_combination (2^37*2^k)*h - (6*2^37*3^f.w)*u

private theorem target_small {f : Family} {k n a z : ℕ} (ok : CRT f k n a z)
    (bound : lo f k n a < 3000000 * den f k n) :
    lo f k n a ≤ num f k*buyer f z := by
  have lt : lo f k n a + den f k n*C < den f k n*M := by
    unfold C M
    omega
  have e : num f k*buyer f z % (den f k n*M) = lo f k n a + den f k n*C :=
    Eq.trans ok (Nat.mod_eq_of_lt lt)
  exact (Nat.le_add_right _ _).trans (e.ge.trans (Nat.mod_le _ _))

theorem transport {i : Fin 5} {k n a z : ℕ}
    (pr : num (families i) k ≤ den (families i) k n)
    (mem : (n=15 ∧ a ∈ words15) ∨ (n=14 ∧ a ∈ words14))
    (ok : CRT (families i) k n a z) :
    ∃ u : ℕ, let D := C+M*u
             let B := buyer (families i) z
             let J := clock (families i) k
             old D < old B ∧ shortcutStep^[J] D = B ∧
             shortcutStep^[J] (9*D-1) = 9*B-1 ∧
             ∀ l, Row314CommonRank.parent l = B → Row314CommonRank.Paid old l := by
  let f := families i
  let B := buyer f z
  have hn := mem.imp And.left And.left
  have h := allCerts i 0 n hn
  obtain ⟨bound,low,high⟩ := exits mem
  have pa : 0 < lo f k n a := by
    rw [lower f k n a (data i).1]
    positivity
  have small : lo f k n a ≤ num f k*B := target_small ok (ratio i k n a hn bound)
  have hq : 0 < den f k n := by unfold den; positivity
  obtain ⟨u,eq⟩ := BankLinearCRT.extract hq (show C<M by decide) small ok
  let D := C+M*u
  change num f k*B = den f k n*D + lo f k n a at eq
  have db : D < B := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (den f k n))
    exact (show den f k n*D < num f k*B by omega).trans_le (Nat.mul_le_mul_right B pr)
  have pd : 0<D := by unfold D C; omega
  have cheap : old D < old B := by
    have oldD : old D = Row314CostedPointed.K*D :=
      native (by unfold D C M; omega) (WalletActualPolePrices.unit_237093 u)
    have oldB : old B = Row314CostedPointed.K*B := buyer_native i z
    rw [oldD,oldB]
    exact Nat.mul_lt_mul_of_pos_left db (Nat.succ_pos _)
  have mid := ray k
  have l : Sound (clock f k) (f.w+k+n+5) (lo f k n a) :=
    join (join (join (sound h.warm) mid) low) (sound (show peel 14 5 1930 = true by decide))
  have r : Sound (clock f k) (f.w+k+n+5) (hi f k n a) := by
    have R := join (join (join (sound h.warmUpper) mid) high)
      (sound (show peel 14 5 1229 = true by decide))
    unfold Sound at R
    rw [show (families i).w+1+k+(n-1)+5=(families i).w+k+n+5 by omega] at R
    exact R
  have left : shortcutStep^[clock f k] D = B := l B D eq
  have right : shortcutStep^[clock f k] (9*D-1) = 9*B-1 := by
    apply r
    change num f k*(9*B-1) = den f k n*(9*D-1)+hi f k n a
    have A : hi f k n a + num f k = 9*lo f k n a + den f k n := by
      rw [hi_eq,lo_eq]
      have rel : hi f k n 0 + num f k = 9*lo f k n 0 + den f k n := relation i k n hn
      linear_combination rel
    have eB : 9*B-1+1=9*B := by omega
    have eD : 9*D-1+1=9*D := by omega
    have e1 := congrArg (fun x => num f k*x) eB
    have e2 := congrArg (fun x => den f k n*x) eD
    nlinarith only [e1,e2,A,eq]
  exact ⟨u,cheap,left,right,fun _ loc => paid pd (by unfold D C M; omega) cheap left right loc⟩

theorem purchase (i : Fin 5) (t : ℕ) {n a : ℕ}
    (mem : (n=15 ∧ a ∈ words15) ∨ (n=14 ∧ a ∈ words14)) :
    let f := families i
    let k := phase f n t
    ∃ r : ℕ, r < period f k n ∧ (∀ z, CRT f k n a z ↔ z % period f k n = r) ∧
      ∀ z, z % period f k n = r →
        ∃ u : ℕ, let D := C+M*u
                 let B := buyer f z
                 let J := clock f k
                 old D < old B ∧ shortcutStep^[J] D = B ∧
                 shortcutStep^[J] (9*D-1) = 9*B-1 ∧
                 ∀ l, Row314CommonRank.parent l = B → Row314CommonRank.Paid old l := by
  have pr := price i t n (mem.imp And.left And.left)
  obtain ⟨r,hr,H⟩ := BankRayCoordinate.residue i (phase (families i) n t) n a
  exact ⟨r,hr,H,fun z hz => transport pr mem ((H z).mpr hz)⟩

#print axioms purchase
end CollatzConjecture.BankRayPurchases
