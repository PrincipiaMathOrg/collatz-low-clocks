import Collatz.Community.Ledger.WalletTertiaryMixed
import Collatz.Community.Ledger.WalletInverseSquare
import Collatz.Community.Ledger.WalletBoundedSeedLoop

namespace CollatzConjecture.WalletTertiaryShortest
open WalletInverseSquare (oddMoves)
open WalletWholeCalledExit (Y B)
open ThreeGradeLadder (oddc)
local notation "T" => shortcutStep
set_option maxRecDepth 16000
set_option maxHeartbeats 950000
set_option exponentiation.threshold 1600

theorem growth (h n : ℕ) : 2^h*(T^[h] n+1)≤3^(oddMoves n h)*(n+2^h) :=by
  induction h with
  | zero =>simp [oddMoves]
  | succ h ih =>
    let m:=T^[h] n
    change 2^h*(m+1)≤3^(oddMoves n h)*(n+2^h) at ih
    rw [Function.iterate_succ_apply']
    change 2^(h+1)*(T m+1)≤3^(oddMoves n h+if Even m then 0 else 1)*(n+2^(h+1))
    by_cases ev : Even m
    · obtain ⟨x,hx⟩:=ev
      have a:T m=x :=by unfold shortcutStep;rw [if_pos ⟨x,hx⟩,hx];omega
      rw [if_pos ⟨x,hx⟩,Nat.add_zero,a,pow_succ]
      rw [hx] at ih
      have b:=Nat.mul_le_mul_right (2^h) (show 0<3^(oddMoves n h) by positivity)
      simp only [Nat.add_zero] at *
      nlinarith only [ih,b]
    · have e:2*T m=3*m+1 :=by unfold shortcutStep;rw [if_neg ev];rw [Nat.even_iff] at ev;omega
      rw [if_neg ev,pow_succ,pow_succ]
      have b:=Nat.mul_le_mul_left (3^(oddMoves n h)) (show n+2^h≤n+2^h*2 by omega)
      have k:=congrArg (fun a=>2^h*a) e
      nlinarith only [ih,b,k]

theorem tiny : ∀ h∈List.range 7,∀ r∈List.range (2^h),
    oddc h r≤6 ∧
    ((T^[h] r)%3^(oddc h r)=137%3^(oddc h r) →
     2*3^(oddc h r)≤3*2^h ∧ 2*(T^[h] r)≤3*r+1) :=by decide +kernel

theorem short {h n t : ℕ} (clock : h<7) (addr : t%729=137) (hit : T^[h] n=t) :
    2*t≤3*n+1 :=by
  let a:=n%2^h
  let q:=n/2^h
  have eq:n=a+2^h*q:=by exact (Nat.mod_add_div n (2^h)).symm
  have ar:a<2^h:=Nat.mod_lt _ (by positivity)
  obtain ⟨f,b⟩:=tiny h (List.mem_range.mpr clock) a (List.mem_range.mpr ar)
  rw [eq,WalletBoundedSeedLoop.run] at hit
  have dv:3^(oddc h a)∣729:=pow_dvd_pow 3 f
  have md:=congrArg (fun z : ℕ=>z%3^(oddc h a)) addr
  change (t%729)%3^(oddc h a)=137%3^(oddc h a) at md
  rw [Nat.mod_mod_of_dvd t dv] at md
  have ma:(T^[h] a)%3^(oddc h a)=137%3^(oddc h a):=by
    rw [←md,←hit,Nat.add_mul_mod_self_left]
  obtain ⟨rate,inter⟩:=b ma
  have scale:=Nat.mul_le_mul_right q rate
  rw [eq];nlinarith only [hit,scale,inter]

theorem few {h n t : ℕ} (clock : 7≤h) (small : oddMoves n h≤4) (hit : T^[h] n=t)
    (big : 224≤t) : t≤n :=by
  have g:=growth h n
  rw [hit] at g
  have rate : 3^(oddMoves n h)≤81:=Nat.pow_le_pow_right (by decide) small
  have H:128≤2^h:=Nat.pow_le_pow_right (n:=2) (by decide) clock
  have z:=g.trans (Nat.mul_le_mul_right (n+2^h) rate)
  zify at H big z ⊢
  have mult:=mul_le_mul_of_nonneg_right H (show (0:ℤ)≤t-80 by omega)
  nlinarith only [z,big,mult]

theorem witnesses {t cap : ℕ} (addr : t%729=137) (lower : 3*cap+1<2*t)
    (upper : 128*t≤243*cap) (big : 224≤t) :
    (∃ n,0<n ∧ n≤cap ∧ T^[7] n=t) ∧
    (∀ n≤cap,∀ h, T^[h] n=t → 7≤h ∧ 5≤oddMoves n h) :=by
  let q:=t/243
  have dv:243∣729:=by decide
  have ad:=congrArg (fun z : ℕ=>z%243) addr
  change (t%729)%243=137 at ad
  rw [Nat.mod_mod_of_dvd t dv] at ad
  have sh:t=137+243*q:=by dsimp [q];omega
  constructor
  · refine ⟨71+128*q,by positivity,by omega,?_⟩
    rw [sh];exact WalletTertiaryMixed.port (by decide +kernel : WalletMatchedCycles.follow 1 7 71=(137,5)) rfl rfl
  · intro n fee h hit
    have full:7≤h:=by by_contra! sm;have bad:=short sm addr hit;omega
    refine ⟨full,?_⟩
    by_contra! small
    have bad:=few full (show oddMoves n h≤4 by omega) hit big
    omega

#print axioms growth
#print axioms tiny
#print axioms witnesses
end CollatzConjecture.WalletTertiaryShortest
