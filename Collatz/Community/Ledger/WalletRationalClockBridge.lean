import Collatz.Community.Ledger.WalletOnlyClockOffset
import Collatz.Community.Ledger.Ray29PivotScreen
namespace CollatzConjecture.WalletRationalClockBridge
open AffineMergeChecker (Aff)
open WalletRationalGerm (Jet T)
open WalletSeparateRationalGerm (At see)
open WalletOnlyClockOffset (normal)
open RaySynchronousPivot (Port probe returns)

def port (f : Aff) : Port:=(f.a,f.s)
def embed (k : ℕ) (p : Port) : Jet:=(p.1,(p.2:ℚ)/2^k)

private theorem injective (k : ℕ) : Function.Injective (embed k) :=by
  rintro ⟨x,a⟩ ⟨y,b⟩ eq
  have one:x=y:=congrArg Prod.fst eq
  have two:(a:ℚ)/2^k=(b:ℚ)/2^k:=congrArg Prod.snd eq
  have ab:a=b:=by exact_mod_cast (div_left_inj₀ (by positivity : (2:ℚ)^k≠0)).mp two
  subst y;subst b;rfl

private theorem walk (D : ℤ) (p : Port) (k : ℕ) :
    T D (embed k p)=embed (k+1) (RaySynchronousPivot.step D p) :=by
  rcases p with ⟨n,a⟩
  unfold T embed RaySynchronousPivot.step RaySynchronousPivot.f
  by_cases ev:n%2=0 <;> simp [ev,pow_succ] <;> ring

private theorem iterate (D : ℤ) (p : Port) (h : ℕ) :
    (T D)^[h] (embed 0 p)=embed h ((RaySynchronousPivot.step D)^[h] p) :=by
  induction h with
  | zero=>rfl
  | succ h ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,walk]

theorem probe_iff (D Z : ℤ) (f g : Aff) (n : ℕ) :
    At D Z n n f g ↔ probe n (port f) D Z=probe n (port g) D Z :=by
  have start (a : Aff) : see D Z 0 a=embed 0 (RaySynchronousPivot.ev D Z (port a)) :=by
    apply Prod.ext
    · change D*(a.a:ℤ)+a.s*Z=D*a.a+Z*a.s;ring
    · simp [see,WalletRationalGerm.atQ,embed,RaySynchronousPivot.ev,port]
  unfold At probe
  rw [start,start,iterate,iterate]
  exact (injective n).eq_iff

/-- The finite synchronous cutoff also decides *arbitrary independent*
ordinary contact on a dyadic neighborhood of the same rational pivot. -/
theorem finite {D Z : ℤ} (odd : D%2=1) (f g : Aff) (pf : 0<f.s) (pg : 0<g.s)
    (k n : ℕ) (x : returns D k (probe n (port (normal f)) D Z))
    (y : returns D k (probe n (port (normal g)) D Z)) :
    (∃ i j d r,WalletSeparateRationalGerm.Compatible D Z d r ∧ WalletSeparateRationalGerm.On d r i j f g) ↔
      probe n (port (normal f)) D Z=probe n (port (normal g)) D Z :=by
  have eq:(∃ i j d r,WalletSeparateRationalGerm.Compatible D Z d r ∧ WalletSeparateRationalGerm.On d r i j f g)
      ↔ ∃ i j,At D Z i j f g :=by
    apply exists_congr;intro i;apply exists_congr;intro j
    exact (WalletSeparateRationalGerm.arbitrary odd i j f g).symm
  rw [eq,WalletOnlyClockOffset.synchronous odd f g pf pg,←RaySynchronousPivot.stable x y]
  exact exists_congr (fun d=>probe_iff D Z _ _ d)
#print axioms probe_iff
#print axioms finite
end CollatzConjecture.WalletRationalClockBridge
