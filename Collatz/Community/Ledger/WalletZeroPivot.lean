import Collatz.Community.Ledger.WalletTernaryBasin
namespace CollatzConjecture.WalletZeroPivot
open WalletRationalGerm (Jet atQ)
open WalletTernaryBasin (F Zero)
open WalletGermComponents (Matches Known)
open NativeUpperPathAPI (Form upper)
open RayComponentCore

def val (d z : ℤ) (f : Form) : ℤ:=d*f.a+f.s*z

private theorem lift {d : ℤ} (odd : d%2=1) (z : ℤ) (x : Label) (n : ℕ) :
    Zero d (atQ d z 0 (norm x n)).1 ↔ Zero d (atQ d z 0 x).1 :=by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>exact (ih (advance x)).trans (WalletRationalGerm.advance_color (P:=fun q=>Zero d q.1) odd (WalletTernaryBasin.zero_jet d) z 0 x)

theorem edge {d : ℤ} (odd : d%2=1) (z : ℤ) (f : Form) (pos : 0<f.a) :
    Matches (fun x=>Zero d (atQ d z 0 x).1) (link f) ↔
    (Zero d (val d z f) ↔ Zero d (9*val d z f-d)) :=by
  have up : (atQ d z 0 ((upper f).a,(upper f).s)).1=9*val d z f-d :=by
    simp only [atQ,upper,val,Nat.cast_sub (show 1≤9*f.a by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    ring
  exact iff_congr (lift odd z (f.a,f.s) f.e) ((lift odd z ((upper f).a,(upper f).s) (upper f).e).trans (Iff.of_eq (congrArg (Zero d) up)))

theorem needed {d : ℤ} (odd : d%2=1) (z : ℤ) (b : Form) (bp : 0<b.a)
    (wall : ¬(Zero d (val d z b) ↔ Zero d (9*val d z b-d))) {fs : List Form} (hp : ∀ f∈fs,0<f.a)
    (n : ℕ) (ok : verify n (link b) (fs.map link)=true) :
    ∃ f∈fs,¬(Zero d (val d z f) ↔ Zero d (9*val d z f-d)) :=by
  by_contra! no
  apply wall
  apply (edge odd z b bp).mp
  apply WalletRationalScreen.verify odd (WalletTernaryBasin.zero_jet d) ok
  intro e mem;obtain ⟨f,hf,rfl⟩:=List.mem_map.mp mem
  exact (edge odd z f (hp f hf)).mpr (no f hf)

theorem needed_exact {d : ℤ} (odd : d%2=1) (z : ℤ) (b : Form) (bp : 0<b.a)
    (wall : ¬(Zero d (val d z b) ↔ Zero d (9*val d z b-d))) {fs : List Form} (hp : ∀ f∈fs,0<f.a)
    (n : ℕ) (ok : WalletPersistentCut.All WalletCutBuyer.step
      (WalletPersistentCut.Joined (WalletCutBuyer.Edges (fs.map link)) id (link b).1 (link b).2) n id) :
    ∃ f∈fs,¬(Zero d (val d z f) ↔ Zero d (9*val d z f-d)) :=by
  by_contra! no
  apply wall
  apply (edge odd z b bp).mp
  apply WalletRationalScreen.ideal id _ _ _ ok odd (WalletTernaryBasin.zero_jet d) z 0
  intro i j mem
  obtain ⟨f,hf,eq⟩:=List.mem_map.mp mem
  have used:=(edge odd z f (hp f hf)).mpr (no f hf)
  rwa [eq] at used

private theorem positive {d n : ℤ} (dp : 0<d) (p : 0<n) : ¬Zero d n :=by
  rintro ⟨j,hit⟩
  have next {a : ℤ} (ha : 0<a) : 0<F d a :=by unfold F;split <;> omega
  have good (k : ℕ) : 0<(F d)^[k] n :=by
    induction k with
    | zero=>exact p
    | succ k ih=>rw [Function.iterate_succ_apply'];exact next ih
  exact (ne_of_gt (good j)) hit

def scan (d : ℤ) : ℕ→ℤ→Option Bool
  | 0,n=>if n=0 then some true else if 0<n ∨ n%d=0 then some false else none
  | k+1,n=>if n=0 then some true else if 0<n ∨ n%d=0 then some false else scan d k (F d n)

theorem sound {d n : ℤ} (dp : 0<d) (odd : d%2=1) {k : ℕ} {b : Bool} (ok : scan d k n=some b) :
    Zero d n ↔ b=true :=by
  have cleared {v : ℤ} (nz : v≠0) (stop : 0<v ∨ v%d=0) : ¬Zero d v :=by
    rcases stop with h|h
    · exact positive dp h
    have eq : d*(v/d)=v:=by simpa [h] using (Int.emod_add_mul_ediv v d)
    have nzd : v/d≠0:=fun h=>nz (by simpa [h] using eq.symm)
    rw [←eq];exact WalletTernaryBasin.multiple odd nzd
  by_cases zero:n=0
  · have rb:b=true:=by cases k <;> simpa [scan,zero] using ok.symm
    exact ⟨fun _=>rb,fun _=>⟨0,zero⟩⟩
  induction k generalizing n with
  | zero=>
    simp only [scan,zero,ite_false] at ok
    split at ok
    · rename_i h;cases ok;simpa using cleared zero h
    · contradiction
  | succ k ih=>
    simp only [scan,zero,ite_false] at ok
    split at ok
    · rename_i h;cases ok;simpa using cleared zero h
    · by_cases hit:F d n=0
      · have rb:b=true:=by cases k <;> simpa [scan,hit] using ok.symm
        exact ⟨fun _=>rb,fun _=>⟨1,hit⟩⟩
      · exact (WalletTernaryBasin.persistent d n).trans (ih ok hit)
#print axioms needed
#print axioms sound
end CollatzConjecture.WalletZeroPivot
