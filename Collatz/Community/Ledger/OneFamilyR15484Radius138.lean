import Collatz.Community.Ledger.OriginalSparseFirstFailure
import Collatz.Community.Ledger.TriplingSurvivingSourceTransfer

namespace CollatzConjecture.OneFamilyR15484Radius138
open Function
open OneFamilyChainEndToEnd (V label_iterate S_mod_nine)
open TriplingOneFamilySparseRequests (Q rank_at_sparse)
open TriplingMersenneSupport (S)
open private on_ray from Collatz.Community.Ledger.TriplingSurvivingSourceTransfer
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def target (k : ℕ) := 96990261421048325190372761915017565093618804428563539247807700743421492985722 + 96990261421048325190372761915017565093618804428563539247807700743421492985856 * k
def donor (k : ℕ) := 90825814078786909003147424052106069186891317544443588650896283092147790413690 + 90825814078786909003147424052106069186891317544443588650896283092147790413824 * k
def large (k : ℕ) := 471691226888467593847494095962495458265955478816769856129388764920283131 + 471691226888467593847494095962495458265955478816769856129388764920283136 * k
def small (k : ℕ) := 441711766194596082395824375185729628956870974218904739530401550323154939 + 441711766194596082395824375185729628956870974218904739530401550323154944 * k

private theorem meets {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h h' a s b t k : ℕ) (sa : 2^h ∣ s) (sb : 2^h' ∣ t)
    (base : TriplingOneFamilyEvenMergers.iter h a = TriplingOneFamilyEvenMergers.iter h' b)
    (slope : TriplingOneFamilyEvenMergers.derivative h a * (s/2^h) =
      TriplingOneFamilyEvenMergers.derivative h' b * (t/2^h')) :
    P (a+s*k) ↔ P (b+t*k) := by
  have eq : shortcutStep^[h] (a+s*k) = shortcutStep^[h'] (b+t*k) := by
    rw [on_ray h a s k sa, on_ray h' b t k sb, base, slope]
  rw [label_iterate hp h (a+s*k), eq]
  exact (label_iterate hp h' (b+t*k)).symm

theorem lower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    P (target k) ↔ P (donor k) := by
  have eq : target k = 96990261421048325190372761915017565093618804428563539247807700743421492985722+96990261421048325190372761915017565093618804428563539247807700743421492985856*k := by unfold target; omega
  rw [eq]
  exact meets hp 4 15 96990261421048325190372761915017565093618804428563539247807700743421492985722 96990261421048325190372761915017565093618804428563539247807700743421492985856 90825814078786909003147424052106069186891317544443588650896283092147790413690 90825814078786909003147424052106069186891317544443588650896283092147790413824 k
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem upper0 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    P (9*target k-1) ↔ P (large k) := by
  have eq : 9*target k-1 = 872912352789434926713354857235158085842569239857071853230269306690793436871497+872912352789434926713354857235158085842569239857071853230269306690793436872704*k := by unfold target; omega
  rw [eq]
  exact meets hp 18 227 872912352789434926713354857235158085842569239857071853230269306690793436871497 872912352789434926713354857235158085842569239857071853230269306690793436872704 471691226888467593847494095962495458265955478816769856129388764920283131 471691226888467593847494095962495458265955478816769856129388764920283136 k
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem upper1 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) :
    P (9*donor k-1) ↔ P (small k) := by
  have eq : 9*donor k-1 = 817432326709082181028326816468954622682021857899992297858066547829330113723209+817432326709082181028326816468954622682021857899992297858066547829330113724416*k := by unfold donor; omega
  rw [eq]
  exact meets hp 18 227 817432326709082181028326816468954622682021857899992297858066547829330113723209 817432326709082181028326816468954622682021857899992297858066547829330113724416 441711766194596082395824375185729628956870974218904739530401550323154939 441711766194596082395824375185729628956870974218904739530401550323154944 k
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem original_of_price {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (price : V (donor k) < V (target k))
    (below : TriplingAgreementBelowWith V P (target k)) : Q P (target k) := by
  have floor : target k ≤ V (target k) := by
    unfold V TriplingOneFamilySparseRequests.rank
    split <;> omega
  have earlier (c : ℕ) (pos : 0 < c) (hit : S c) (lt : c < target k) : Q P c := by
    apply below c pos (S_mod_nine hit)
    rw [show V c = c from rank_at_sparse hit]
    exact lt.trans_le floor
  have bought : Q P (donor k) := below _ (by unfold donor; omega) (by unfold donor; omega) price
  have r0 := OriginalSparseFirstFailure.paid_of_earlier hp (B := target k) earlier
    (y := large k) (by unfold large; omega) (by unfold large target; omega)
  have r1 := OriginalSparseFirstFailure.paid_of_earlier hp (B := target k) earlier
    (y := small k) (by unfold small; omega) (by unfold small target; omega)
  exact (lower hp k).trans (bought.trans ((upper1 hp k).trans (r1.trans (r0.symm.trans (upper0 hp k).symm))))

#print axioms lower
#print axioms upper0
#print axioms upper1
#print axioms original_of_price
end CollatzConjecture.OneFamilyR15484Radius138
