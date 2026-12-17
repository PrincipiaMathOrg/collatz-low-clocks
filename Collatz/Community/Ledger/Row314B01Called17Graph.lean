import Collatz.Community.Ledger.Row314CompFiveGraph
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.Row314B01Called17Graph
open ThreeHeightSixGateCertificates (Form value)
open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header headerCore)
open Row314EnvelopePaths (Claim Edge)

/-- Coarse disjointness already holds modulo 2^13 · 3^5. -/
def family : Form := ⟨1799506,1990656⟩

private def clear (e : Edge) : Bool :=
  match e.prior with
  | some _ => true
  | none =>
    let d := Nat.gcd e.gate.form.slope family.slope
    decide (e.gate.form.constant % d ≠ family.constant % d)

private theorem excludes {e : Edge} (bare : e.prior=none) (ok : clear e=true) (i j : ℕ) :
    value e.gate.form i ≠ value family j := by
  unfold clear at ok
  rw [bare] at ok
  intro eq
  have he := congrArg (fun n => n % Nat.gcd e.gate.form.slope family.slope) eq
  have hf := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left e.gate.form.slope family.slope)
  have hg := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right e.gate.form.slope family.slope)
  apply of_decide_eq_true ok
  change (e.gate.form.constant+e.gate.form.slope*i)%_ = (family.constant+family.slope*j)%_ at he
  simpa [Nat.add_mod,Nat.mul_mod,hf,hg] using he

def sample (i : ℕ) : Bool :=
  match book.get i with
  | none => true
  | some n => n.edges.all clear

def Good (start count : ℕ) := ∀ i, start ≤ i → i < start + count → sample i = true

theorem page {a n : ℕ} (ok : (List.range n).all (fun t => sample (a+t)) = true) : Good a n := by
  intro i ge lt
  have h := List.all_eq_true.mp ok (i-a) (List.mem_range.mpr (by omega : i-a<n))
  simpa only [show a+(i-a)=i by omega] using h

theorem join {a n m : ℕ} (left : Good a n) (right : Good (a+n) m) : Good a (n+m) := by
  intro i ge lt
  by_cases h : i<a+n
  · exact left i ge h
  · exact right i (by omega) (by omega)

theorem bounded {i : ℕ} {c : Claim} (found : header i=some c) : i<4865 := by
  by_contra outside
  change (if i<4865 then headerCore i else none)=some c at found
  split at found
  · omega
  · contradiction

private theorem excludes_path {G : ℕ → Option Row314EnvelopeFootprintBatch.Node}
    {hdr : Row314EnvelopeFootprintBatch.Header}
    (lim : ∀ k d, hdr k=some d → k<4865)
    (checked : ∀ k n, k<4865 → G k=some n → n.edges.all clear=true)
    {i v c : ℕ} (used : Row314AffineTerminals.Terminal G hdr i v c)
    (j : ℕ) : i<4865 → c ≠ value family j := by
  induction used with
  | @primitive i v n e found member bare =>
    exact fun small => excludes bare (List.all_eq_true.mp (checked i n small found) e member) v j
  | via _ _ _ _ _ seen _ ih => exact fun _ => ih (lim _ _ seen)

set_option maxRecDepth 160000
set_option maxHeartbeats 100000000

private theorem page0 : Good 0 96 := page (by decide +kernel)
private theorem page96 : Good 96 96 := page (by decide +kernel)
private theorem page192 : Good 192 96 := page (by decide +kernel)
private theorem page288 : Good 288 96 := page (by decide +kernel)
private theorem page384 : Good 384 96 := page (by decide +kernel)
private theorem page480 : Good 480 96 := page (by decide +kernel)
private theorem page576 : Good 576 96 := page (by decide +kernel)
private theorem page672 : Good 672 96 := page (by decide +kernel)
private theorem page768 : Good 768 96 := page (by decide +kernel)
private theorem page864 : Good 864 96 := page (by decide +kernel)
private theorem page960 : Good 960 96 := page (by decide +kernel)
private theorem page1056 : Good 1056 96 := page (by decide +kernel)
private theorem page1152 : Good 1152 96 := page (by decide +kernel)
private theorem page1248 : Good 1248 96 := page (by decide +kernel)
private theorem page1344 : Good 1344 96 := page (by decide +kernel)
private theorem page1440 : Good 1440 96 := page (by decide +kernel)
private theorem page1536 : Good 1536 96 := page (by decide +kernel)
private theorem page1632 : Good 1632 96 := page (by decide +kernel)
private theorem page1728 : Good 1728 96 := page (by decide +kernel)
private theorem page1824 : Good 1824 96 := page (by decide +kernel)
private theorem page1920 : Good 1920 96 := page (by decide +kernel)
private theorem page2016 : Good 2016 96 := page (by decide +kernel)
private theorem page2112 : Good 2112 96 := page (by decide +kernel)
private theorem page2208 : Good 2208 96 := page (by decide +kernel)
private theorem page2304 : Good 2304 96 := page (by decide +kernel)
private theorem page2400 : Good 2400 96 := page (by decide +kernel)
private theorem page2496 : Good 2496 96 := page (by decide +kernel)
private theorem page2592 : Good 2592 96 := page (by decide +kernel)
private theorem page2688 : Good 2688 96 := page (by decide +kernel)
private theorem page2784 : Good 2784 96 := page (by decide +kernel)
private theorem page2880 : Good 2880 96 := page (by decide +kernel)
private theorem page2976 : Good 2976 96 := page (by decide +kernel)
private theorem page3072 : Good 3072 96 := page (by decide +kernel)
private theorem page3168 : Good 3168 96 := page (by decide +kernel)
private theorem page3264 : Good 3264 96 := page (by decide +kernel)
private theorem page3360 : Good 3360 96 := page (by decide +kernel)
private theorem page3456 : Good 3456 96 := page (by decide +kernel)
private theorem page3552 : Good 3552 96 := page (by decide +kernel)
private theorem page3648 : Good 3648 96 := page (by decide +kernel)
private theorem page3744 : Good 3744 96 := page (by decide +kernel)
private theorem page3840 : Good 3840 96 := page (by decide +kernel)
private theorem page3936 : Good 3936 96 := page (by decide +kernel)
private theorem page4032 : Good 4032 96 := page (by decide +kernel)
private theorem page4128 : Good 4128 96 := page (by decide +kernel)
private theorem page4224 : Good 4224 96 := page (by decide +kernel)
private theorem page4320 : Good 4320 96 := page (by decide +kernel)
private theorem page4416 : Good 4416 96 := page (by decide +kernel)
private theorem page4512 : Good 4512 96 := page (by decide +kernel)
private theorem page4608 : Good 4608 96 := page (by decide +kernel)
private theorem page4704 : Good 4704 96 := page (by decide +kernel)
private theorem page4800 : Good 4800 65 := page (by decide +kernel)

private theorem all_pages : Good 0 4865 := (join (join (join (join (join (join page0 page96) (join page192 page288)) (join (join page384 page480) (join page576 page672))) (join (join (join page768 page864) (join page960 page1056)) (join (join page1152 page1248) (join page1344 page1440)))) (join (join (join (join page1536 page1632) (join page1728 page1824)) (join (join page1920 page2016) (join page2112 page2208))) (join (join (join page2304 page2400) (join page2496 page2592)) (join (join page2688 page2784) (join page2880 page2976))))) (join (join (join (join (join page3072 page3168) (join page3264 page3360)) (join (join page3456 page3552) (join page3648 page3744))) (join (join (join page3840 page3936) (join page4032 page4128)) (join (join page4224 page4320) (join page4416 page4512)))) (join (join page4608 page4704) page4800)))

private theorem after_end (j : ℕ) : book.get (j+4865)=none := by rfl

private theorem found_bounded {i : ℕ} {n : Row314EnvelopeFootprintBatch.Node}
    (found : book.get i=some n) : i<4865 := by
  by_contra bad
  have out := after_end (i-4865)
  rw [show i-4865+4865=i by omega,found] at out
  contradiction

theorem no_endpoint_class {i v c : ℕ} (path : Used i v c) (j : ℕ) : c ≠ value family j := by
  have checked : ∀ k n, k<4865 → book.get k=some n → n.edges.all clear=true := by
    intro k n small found
    have ok := all_pages k (Nat.zero_le _) small
    unfold sample at ok
    rw [found] at ok
    exact ok
  apply excludes_path (G:=book.get) (hdr:=header) (fun _ _ => bounded) checked path j
  cases path with
  | primitive found _ _ => exact found_bounded found
  | via found _ _ _ _ _ _ => exact found_bounded found

/-- The entire physical b81_42[28] licence is in the excluded coarse class. -/
theorem no_endpoint {i v c : ℕ} (path : Used i v c) (j : ℕ) :
    c ≠ 127132253902162+507227047723008*j := by
  have eq : 127132253902162+507227047723008*j =
      value family (63864501+254803968*j) := by change _=1799506+1990656*_; omega
  rw [eq]
  exact no_endpoint_class path _

end CollatzConjecture.Row314B01Called17Graph
