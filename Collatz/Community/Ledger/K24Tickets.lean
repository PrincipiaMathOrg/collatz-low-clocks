import Collatz.Community.Ledger.Row314PositiveFloor
import Collatz.Community.Ledger.K24GateRayChartPrice
import Collatz.Community.Ledger.Row314BinarySeed
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.NativeUpperPathAPI
import Collatz.Community.Ledger.Row314CommonRank
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Licensed affine translations of the (2,24) buyer.
Each catalogue entry stores the FIRST available nonnegative point, not
necessarily the printed intercept. Interior books use residue classes.
Direct gates require a nonnegative parameter at their printed intercept. -/
namespace CollatzConjecture.K24Tickets
open ThreeHeightSixGateCertificates (Avoids)
open Row314FootInterior (Receipt)
open Row314JointInterior (PathData)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
open Row314TwoFamilyIndependentFootprints (Shield)
open NativeUpperPathAPI (Form Q value upper)
noncomputable section
set_option maxRecDepth 65000
set_option maxHeartbeats 50000000
set_option Elab.async false
set_option exponentiation.threshold 4096

def A : ℕ := 178487402196754
def M : ℕ := 190210142896128
def cap : ℕ := 2^30
def B (u : ℕ) := A + M*u
def buyer : Form := ⟨A,M,30⟩

structure GateData where
  x : ℕ
  m : ℕ
  p : ℕ
  q : ℕ
  license : ∀ t, Floor LowDonors (x+m*t)

def interior {rs : List Receipt} (book : PathData rs) (i p q : ℕ)
    (ok : i < rs.length := by decide +kernel) : GateData :=
  let f := rs[i].gate.form
  ⟨f.constant%f.slope,f.slope,p,q,by
    intro t
    refine .inl (.inr (.inl ⟨rs,book,rs[i],List.getElem_mem _,?_⟩))
    exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_mod _ _)⟩

def direct (x m p q : ℕ) (lic : ∀ t, Row314DirectSupport.Donors (x+m*t)) : GateData :=
  ⟨x,m,p,q,fun t => .inl (.inr (.inr (.inl (lic t))))⟩

def Clean (x m : ℕ) : Prop :=
  x%2304=2098 ∧ m%2304=0 ∧
  Avoids x m 2304 1522 ∧ Avoids x m 4608 370 ∧
  Avoids x m 9216 2674 ∧ Avoids x m 9437184 6010930
instance (x m : ℕ) : Decidable (Clean x m) := by unfold Clean;infer_instance

def GateOK (g : GateData) : Prop :=
  0<g.x ∧ g.m=2^g.p*3^g.q ∧ Clean g.x g.m ∧ g.x<cap*A ∧ g.m≤cap*M
instance (g : GateData) : Decidable (GateOK g) := by unfold GateOK;infer_instance

def section0 : List GateData := [
  interior .b4608_1202Path 1 35 2,
  interior .b4608_1202Path 2 22 6,
  interior .b4608_1202Path 3 30 2,
  interior .b4608_1202Path 4 26 8,
  interior .b4608_1202Path 5 34 5,
  interior .b4608_1202Path 6 35 7,
  interior .b4608_1202Path 7 30 8,
  interior .b4608_1202Path 8 33 5,
  interior .b4608_1202Path 9 34 6,
  interior .b4608_1202Path 10 28 12,
  interior .b4608_1202Path 11 33 9,
  interior .b4608_1202Path 12 24 11,
  interior .b4608_1202Path 13 34 7,
  interior .b4608_1202Path 14 29 3,
  interior .b4608_1202Path 15 30 9,
  interior .b4608_1202Path 16 35 6,
  interior .b4608_1202Path 17 35 5,
  interior .b4608_1202Path 18 29 7,
  interior .b4608_1202Path 19 35 3,
  interior .b4608_1202Path 20 28 7,
  interior .b4608_1202Path 21 31 2,
  interior .b4608_2738Path 1 25 5,
  interior .b4608_2738Path 2 33 3,
  interior .b4608_2738Path 3 35 6,
  interior .b4608_2738Path 4 27 11,
  interior .b4608_2738Path 5 31 2,
  interior .b13824_178Path 1 31 2,
  interior .b13824_178Path 2 32 5,
  interior .b13824_178Path 3 31 5,
  interior .b13824_178Path 4 24 11,
  interior .b13824_178Path 5 32 2,
  interior .b13824_10930Path 1 35 2,
  interior .b13824_10930Path 2 30 6,
  interior .b13824_10930Path 3 32 7,
  interior .b13824_10930Path 4 26 11,
  interior .b13824_10930Path 5 34 2,
  interior .b13824_12466Path 1 31 7,
  interior .b13824_12466Path 2 25 5,
  interior .b13824_12466Path 3 35 2,
  interior .b13824_11442Path 1 33 4,
  interior .b13824_11442Path 2 25 16,
  interior .b13824_11442Path 3 29 11,
  interior .b13824_11442Path 4 35 9,
  interior .b13824_11442Path 5 33 10,
  interior .b13824_11442Path 6 31 9,
  interior .b13824_11442Path 7 28 7,
  interior .b13824_11442Path 8 32 4,
  interior .b13824_11442Path 9 34 5,
  interior .b13824_11442Path 10 31 4,
  interior .b13824_11442Path 11 31 3,
  interior .b13824_11442Path 12 29 2,
  interior .b13824_12978Path 1 25 6,
  interior .b13824_12978Path 2 32 4,
  interior .b13824_12978Path 3 34 4,
  interior .b13824_12978Path 4 35 5]
def section55 : List GateData := [
  interior .b13824_12978Path 5 35 2,
  interior .b13824_4274Path 1 25 6,
  interior .b13824_4274Path 2 30 4,
  interior .b13824_4274Path 3 31 4,
  interior .b13824_4274Path 4 35 3,
  interior .b13824_4274Path 5 31 7,
  interior .b13824_4274Path 6 32 3,
  interior .b13824_4274Path 7 34 6,
  interior .b13824_4274Path 8 29 2,
  interior .b13824_8882Path 1 27 4,
  interior .b13824_8882Path 2 34 4,
  interior .b13824_8882Path 3 35 2,
  interior .b41472_18610Path 0 22 4,
  interior .b41472_18610Path 1 34 5,
  interior .b41472_18610Path 2 32 6,
  interior .b41472_18610Path 3 34 2,
  interior .b41472_9394Path 1 33 3,
  interior .b41472_9394Path 2 21 11,
  interior .b41472_9394Path 3 33 7,
  interior .b41472_9394Path 4 22 8,
  interior .b41472_9394Path 5 32 5,
  interior .b41472_9394Path 6 32 2,
  interior .b41472_23218Path 1 31 8,
  interior .b41472_23218Path 2 29 7,
  interior .b41472_23218Path 3 32 8,
  interior .b41472_23218Path 4 22 15,
  interior .b41472_23218Path 5 30 13,
  interior .b41472_23218Path 6 28 7,
  interior .b41472_23218Path 7 26 10,
  interior .b41472_23218Path 8 27 7,
  interior .b41472_23218Path 9 33 2,
  interior .b41472_37042Path 0 25 2,
  interior .b41472_1714Path 1 26 7,
  interior .b41472_1714Path 2 34 5,
  interior .b41472_1714Path 3 34 6,
  interior .b41472_1714Path 4 33 7,
  interior .b41472_1714Path 5 35 5,
  interior .b41472_1714Path 6 31 6,
  interior .b41472_1714Path 7 28 11,
  interior .b41472_1714Path 8 33 6,
  interior .b41472_1714Path 9 33 4,
  interior .b41472_1714Path 10 35 4,
  interior .b41472_1714Path 11 34 9,
  interior .b41472_1714Path 12 33 9,
  interior .b41472_1714Path 13 34 8,
  interior .b41472_1714Path 14 34 2,
  interior .b41472_15538Path 0 29 3,
  interior .b41472_15538Path 1 30 7,
  interior .b41472_15538Path 2 33 5,
  interior .b41472_15538Path 3 32 8,
  interior .b41472_15538Path 4 24 12,
  interior .b41472_15538Path 5 35 5,
  interior .b41472_15538Path 6 23 12,
  interior .b41472_15538Path 7 28 11,
  interior .b41472_15538Path 8 35 6]
def section110 : List GateData := [
  interior .b41472_15538Path 9 33 4,
  interior .b41472_15538Path 10 34 5,
  interior .b41472_15538Path 11 33 5,
  interior .b41472_15538Path 12 33 9,
  interior .b41472_15538Path 13 32 10,
  interior .b41472_15538Path 14 35 8,
  interior .b41472_15538Path 15 35 6,
  interior .b41472_15538Path 16 33 2,
  interior .b41472_17074Path 1 31 8,
  interior .b41472_17074Path 2 33 3,
  interior .b41472_17074Path 3 34 7,
  interior .b41472_17074Path 4 34 2,
  interior .b41472_7858Path 1 32 5,
  interior .b41472_7858Path 2 32 8,
  interior .b41472_7858Path 3 33 8,
  interior .b41472_7858Path 4 32 8,
  interior .b41472_7858Path 5 30 8,
  interior .b41472_7858Path 6 32 6,
  interior .b41472_7858Path 7 31 6,
  interior .b41472_7858Path 8 24 12,
  interior .b41472_7858Path 9 31 2,
  interior .b41472_21682Path 1 32 5,
  interior .b41472_21682Path 2 35 7,
  interior .b41472_21682Path 3 32 8,
  interior .b41472_21682Path 4 30 8,
  interior .b41472_21682Path 5 24 9,
  interior .b41472_21682Path 6 35 11,
  interior .b41472_21682Path 7 33 11,
  interior .b41472_21682Path 8 35 7,
  interior .b41472_21682Path 9 35 4,
  interior .b41472_21682Path 10 27 2,
  interior .b41472_35506Path 1 32 5,
  interior .b41472_35506Path 2 35 7,
  interior .b41472_35506Path 3 32 8,
  interior .b41472_35506Path 4 30 8,
  interior .b41472_35506Path 5 32 6,
  interior .b41472_35506Path 6 31 6,
  interior .b41472_35506Path 7 34 9,
  interior .b41472_35506Path 8 24 13,
  interior .b41472_35506Path 9 35 2,
  interior .b41472_28338Path 0 26 2,
  interior .b41472_28338Path 1 35 3,
  interior .b41472_28338Path 2 32 2,
  interior .b41472_28338Path 3 30 5,
  interior .b41472_28338Path 4 27 2,
  interior .b41472_16050Path 1 35 2,
  interior .b41472_16050Path 2 34 3,
  interior .b41472_29874Path 0 32 2,
  interior .b41472_29874Path 1 34 7,
  interior .b41472_29874Path 2 26 8,
  interior .b41472_29874Path 3 27 5,
  interior .b41472_29874Path 4 19 11,
  interior .b41472_29874Path 5 32 10,
  interior .b41472_29874Path 6 28 13,
  interior .b41472_29874Path 7 35 7]
def section165 : List GateData := [
  interior .b41472_29874Path 8 27 7,
  interior .b41472_29874Path 9 35 2,
  interior .b41472_6834Path 1 25 7,
  interior .b41472_6834Path 2 32 5,
  interior .b41472_6834Path 3 34 5,
  interior .b41472_6834Path 4 34 2,
  interior .b41472_6834Path 5 34 7,
  interior .b41472_6834Path 6 33 7,
  interior .b41472_6834Path 7 35 5,
  interior .b41472_6834Path 8 34 11,
  interior .b41472_6834Path 9 33 5,
  interior .b41472_6834Path 10 35 2,
  interior .b41472_6834Path 11 30 5,
  interior .b41472_6834Path 12 34 5,
  interior .b41472_6834Path 13 34 3,
  interior .b41472_6834Path 14 33 9,
  interior .b41472_6834Path 15 35 2,
  interior .b41472_3762Path 0 34 2,
  interior .b41472_3762Path 1 35 2,
  interior .b41472_3762Path 2 22 14,
  interior .b41472_3762Path 3 35 8,
  interior .b41472_3762Path 4 26 15,
  interior .b41472_3762Path 5 35 10,
  interior .b41472_3762Path 6 35 7,
  interior .b41472_3762Path 7 34 3,
  interior .b41472_3762Path 8 35 5,
  interior .b41472_3762Path 9 32 9,
  interior .b41472_3762Path 10 32 6,
  interior .b41472_3762Path 11 34 9,
  interior .b41472_3762Path 12 33 5,
  interior .b41472_3762Path 13 28 7,
  interior .b41472_3762Path 14 27 11,
  interior .b41472_3762Path 15 32 10,
  interior .b41472_3762Path 16 27 12,
  interior .b41472_3762Path 17 25 14,
  interior .b41472_3762Path 18 32 5,
  interior .b41472_17586Path 1 30 4,
  interior .b41472_17586Path 2 32 9,
  interior .b41472_17586Path 3 30 12,
  interior .b41472_17586Path 4 34 10,
  interior .b41472_17586Path 5 21 11,
  interior .b41472_17586Path 6 33 7,
  interior .b41472_17586Path 7 22 8,
  interior .b41472_17586Path 8 32 2,
  interior .b41472_22194Path 0 25 2,
  interior .b41472_13490Path 1 27 5,
  interior .b41472_13490Path 2 35 3,
  interior .b41472_13490Path 3 35 2,
  interior .b41472_41138Path 1 25 7,
  interior .b41472_41138Path 2 30 5,
  interior .b41472_41138Path 3 33 2,
  interior .b124416_46258Path 0 22 5,
  interior .b124416_46258Path 1 34 10,
  interior .b124416_46258Path 2 33 6,
  interior .b124416_46258Path 3 28 9]
def section220 : List GateData := [
  interior .b124416_46258Path 4 33 2,
  interior .b124416_73906Path 1 31 9,
  interior .b124416_73906Path 2 35 5,
  interior .b124416_73906Path 3 34 5,
  interior .b124416_73906Path 4 31 11,
  interior .b124416_73906Path 5 27 14,
  interior .b124416_73906Path 6 34 10,
  interior .b124416_73906Path 7 29 7,
  interior .b124416_73906Path 8 35 2,
  interior .b124416_115378Path 1 34 2,
  interior .b124416_6322Path 0 29 3,
  interior .b124416_6322Path 1 33 9,
  interior .b124416_6322Path 2 34 6,
  interior .b124416_6322Path 3 32 4,
  interior .b124416_6322Path 4 31 4,
  interior .b124416_6322Path 5 29 5,
  interior .b124416_6322Path 6 33 5,
  interior .b124416_6322Path 7 34 6,
  interior .b124416_6322Path 8 26 5,
  interior .b124416_6322Path 9 34 3,
  interior .b124416_6322Path 10 35 2,
  interior .b124416_6322Path 11 35 6,
  interior .b124416_6322Path 12 32 8,
  interior .b124416_6322Path 13 33 7,
  interior .b124416_6322Path 14 35 3,
  interior .b124416_6322Path 15 32 3,
  interior .b124416_6322Path 16 33 2,
  interior .b124416_6322Path 17 33 10,
  interior .b124416_6322Path 18 35 3,
  interior .b124416_6322Path 19 25 5,
  interior .b124416_89266Path 1 32 6,
  interior .b124416_89266Path 2 35 8,
  interior .b124416_89266Path 3 32 9,
  interior .b124416_89266Path 4 30 9,
  interior .b124416_89266Path 5 34 9,
  interior .b124416_89266Path 6 34 7,
  interior .b124416_89266Path 7 23 15,
  interior .b124416_89266Path 8 30 14,
  interior .b124416_89266Path 9 35 11,
  interior .b124416_89266Path 10 30 12,
  interior .b124416_89266Path 11 35 10,
  interior .b124416_89266Path 12 34 11,
  interior .b124416_89266Path 13 27 14,
  interior .b124416_89266Path 14 30 6,
  interior .b124416_89266Path 15 35 2,
  interior .b124416_89266Path 16 34 2,
  interior .b124416_20146Path 1 32 2,
  interior .b124416_103090Path 0 35 2,
  interior .b124416_103090Path 1 25 10,
  interior .b124416_103090Path 2 31 12,
  interior .b124416_103090Path 3 33 8,
  interior .b124416_103090Path 4 32 4,
  interior .b124416_103090Path 5 34 3,
  interior .b124416_103090Path 6 32 5,
  interior .b124416_103090Path 7 17 13]
def section275 : List GateData := [
  interior .b124416_103090Path 8 35 3,
  interior .b124416_103090Path 9 23 11,
  interior .b124416_103090Path 10 33 5,
  interior .b124416_103090Path 11 28 8,
  interior .b124416_103090Path 12 33 4,
  interior .b124416_103090Path 13 30 11,
  interior .b124416_103090Path 14 28 8,
  interior .b124416_103090Path 15 35 6,
  interior .b124416_103090Path 16 35 3,
  interior .b124416_103090Path 17 34 4,
  interior .b124416_103090Path 18 33 10,
  interior .b124416_103090Path 19 23 13,
  interior .b124416_103090Path 20 25 5,
  interior .b124416_33970Path 1 32 3,
  interior .b124416_33970Path 2 22 9,
  interior .b124416_33970Path 3 33 2,
  interior .b124416_44722Path 1 26 8,
  interior .b124416_44722Path 2 34 6,
  interior .b124416_44722Path 3 34 7,
  interior .b124416_44722Path 4 33 8,
  interior .b124416_44722Path 5 35 6,
  interior .b124416_44722Path 6 34 2,
  interior .b124416_44722Path 7 32 2,
  interior .b124416_86194Path 1 34 2,
  interior .b124416_86194Path 2 35 2,
  interior .b124416_113842Path 1 25 8,
  interior .b124416_113842Path 2 34 2,
  interior .b124416_113842Path 3 35 2,
  interior .b124416_42162Path 0 30 3,
  interior .b124416_42162Path 1 35 7,
  interior .b124416_42162Path 2 33 8,
  interior .b124416_42162Path 3 33 7,
  interior .b124416_42162Path 4 18 13,
  interior .b124416_42162Path 5 25 14,
  interior .b124416_42162Path 6 35 2,
  interior .b124416_42162Path 7 31 9,
  interior .b124416_42162Path 8 29 10,
  interior .b124416_42162Path 9 34 12,
  interior .b124416_42162Path 10 30 10,
  interior .b124416_42162Path 11 34 8,
  interior .b124416_42162Path 12 35 3,
  interior .b124416_60594Path 0 26 2,
  interior .b124416_60594Path 1 35 2,
  interior .b124416_60594Path 2 34 5,
  interior .b124416_60594Path 3 34 2,
  interior .b124416_60594Path 4 23 10,
  interior .b124416_60594Path 5 31 3,
  interior .b124416_60594Path 6 34 5,
  interior .b124416_60594Path 7 28 10,
  interior .b124416_60594Path 8 33 8,
  interior .b124416_60594Path 9 35 4,
  interior .b124416_60594Path 10 33 5,
  interior .b124416_32946Path 1 34 4,
  interior .b124416_32946Path 2 32 2,
  interior .b124416_32946Path 3 33 2]
def section330 : List GateData := [
  interior .b124416_9906Path 1 30 5,
  interior .b124416_9906Path 2 35 6,
  interior .b124416_9906Path 3 28 12,
  interior .b124416_9906Path 4 34 12,
  interior .b124416_9906Path 5 32 11,
  interior .b124416_9906Path 6 33 11,
  interior .b124416_9906Path 7 30 9,
  interior .b124416_9906Path 8 26 15,
  interior .b124416_9906Path 9 34 11,
  interior .b124416_9906Path 10 34 2,
  interior .b124416_51378Path 1 35 2,
  interior .b124416_23730Path 0 30 2,
  interior .b124416_65202Path 1 30 5,
  interior .b124416_65202Path 2 31 4,
  interior .b124416_65202Path 3 22 9,
  interior .b124416_65202Path 4 34 2,
  interior .b124416_106674Path 1 25 8,
  interior .b124416_106674Path 2 32 6,
  interior .b124416_106674Path 3 34 6,
  interior .b124416_106674Path 4 32 2,
  interior .b124416_37554Path 0 28 2,
  interior .b124416_37554Path 1 34 4,
  interior .b124416_37554Path 2 34 10,
  interior .b124416_37554Path 3 33 5,
  interior .b124416_37554Path 4 35 5,
  interior .b124416_37554Path 5 35 8,
  interior .b124416_37554Path 6 28 8,
  interior .b124416_37554Path 7 27 12,
  interior .b124416_37554Path 8 32 11,
  interior .b124416_37554Path 9 27 13,
  interior .b124416_37554Path 10 25 15,
  interior .b124416_37554Path 11 32 6,
  interior .b124416_79026Path 1 30 5,
  interior .b124416_79026Path 2 31 4,
  interior .b124416_79026Path 3 22 9,
  interior .b124416_79026Path 4 35 5,
  interior .b124416_79026Path 5 32 8,
  interior .b124416_79026Path 6 21 10,
  interior .b124416_79026Path 7 33 9,
  interior .b124416_79026Path 8 35 6,
  interior .b124416_79026Path 9 35 2,
  interior .b124416_79026Path 10 32 7,
  interior .b124416_79026Path 11 31 7,
  interior .b124416_79026Path 12 34 10,
  interior .b124416_79026Path 13 24 14,
  interior .b124416_79026Path 14 33 4,
  interior .b124416_79026Path 15 35 3,
  interior .b124416_20658Path 1 32 5,
  interior .b124416_20658Path 2 29 7,
  interior .b124416_20658Path 3 34 10,
  interior .b124416_20658Path 4 28 12,
  interior .b124416_20658Path 5 34 9,
  interior .b124416_20658Path 6 30 11,
  interior .b124416_20658Path 7 34 7,
  interior .b124416_20658Path 8 35 10]
def section385 : List GateData := [
  interior .b124416_20658Path 9 35 7,
  interior .b124416_20658Path 10 31 5,
  interior .b124416_20658Path 11 33 2,
  interior .b124416_103602Path 1 31 9,
  interior .b124416_103602Path 2 30 5,
  interior .b124416_103602Path 3 34 8,
  interior .b124416_103602Path 4 35 2,
  interior .b124416_75954Path 1 29 2,
  interior .b124416_31410Path 1 25 8,
  interior .b124416_31410Path 2 32 6,
  interior .b124416_31410Path 3 34 6,
  interior .b124416_31410Path 4 35 2,
  interior .b124416_31410Path 5 33 8,
  interior .b124416_31410Path 6 31 6,
  interior .b124416_31410Path 7 28 5,
  interior .b124416_31410Path 8 28 11,
  interior .b124416_31410Path 9 35 4,
  interior .b124416_31410Path 10 33 2,
  interior .b124416_114354Path 1 31 9,
  interior .b124416_114354Path 2 34 5,
  interior .b124416_114354Path 3 34 8,
  interior .b124416_114354Path 4 27 8,
  interior .b124416_114354Path 5 32 11,
  interior .b124416_114354Path 6 30 14,
  interior .b124416_114354Path 7 28 12,
  interior .b124416_114354Path 8 35 8,
  interior .b124416_114354Path 9 34 2,
  interior .b124416_8370Path 1 32 2,
  interior .b124416_49842Path 1 30 5,
  interior .b124416_49842Path 2 35 3,
  interior .b124416_49842Path 3 21 12,
  interior .b124416_49842Path 4 33 8,
  interior .b124416_49842Path 5 22 9,
  interior .b124416_49842Path 6 35 7,
  interior .b124416_49842Path 7 35 11,
  interior .b124416_49842Path 8 31 12,
  interior .b124416_49842Path 9 26 14,
  interior .b124416_49842Path 10 30 8,
  interior .b124416_49842Path 11 26 11,
  interior .b124416_49842Path 12 34 8,
  interior .b124416_49842Path 13 35 10,
  interior .b124416_49842Path 14 30 11,
  interior .b124416_49842Path 15 27 12,
  interior .b124416_49842Path 16 28 16,
  interior .b124416_49842Path 17 34 8,
  interior .b124416_49842Path 18 33 6,
  interior .b124416_49842Path 19 34 2,
  interior .b124416_77490Path 1 34 2,
  interior .b124416_27314Path 1 27 6,
  interior .b124416_27314Path 2 34 2,
  interior .b41472_100Path 0 26 2,
  interior .b41472_100Path 1 35 5,
  interior .b41472_100Path 2 35 2,
  interior .b41472_100Path 3 35 3,
  interior .b41472_100Path 4 34 4]
def section440 : List GateData := [
  interior .b41472_100Path 5 32 2,
  interior .b41472_9316Path 0 35 2,
  interior .b41472_9316Path 1 31 11,
  interior .b41472_9316Path 2 32 8,
  interior .b41472_9316Path 3 34 3,
  interior .b41472_9316Path 4 29 5,
  interior .b41472_23140Path 0 27 2,
  interior .b41472_2404Path 0 27 2,
  interior .b41472_30052Path 0 32 2,
  interior .b41472_30052Path 1 31 5,
  interior .b41472_30052Path 2 25 7,
  interior .b41472_30052Path 3 32 5,
  interior .b41472_30052Path 4 31 5,
  interior .b41472_30052Path 5 23 12,
  interior .b41472_30052Path 6 32 8,
  interior .b41472_30052Path 7 26 6,
  interior .b41472_34660Path 0 34 2,
  interior .b41472_34660Path 1 34 5,
  interior .b41472_34660Path 2 27 11,
  interior .b41472_34660Path 3 32 3,
  interior .b41472_34660Path 4 32 7,
  interior .b41472_34660Path 5 35 9,
  interior .b41472_34660Path 6 31 11,
  interior .b41472_34660Path 7 31 9,
  interior .b41472_34660Path 8 34 8,
  interior .b41472_34660Path 9 33 6,
  interior .b41472_34660Path 10 24 11,
  interior .b41472_34660Path 11 35 9,
  interior .b41472_34660Path 12 16 15,
  interior .b41472_34660Path 13 31 4,
  interior .b41472_34660Path 14 33 2,
  interior .b41472_34660Path 15 29 7,
  interior .b41472_34660Path 16 28 7,
  interior .b41472_34660Path 17 21 10,
  interior .b41472_34660Path 18 35 3,
  interior .b41472_34660Path 19 30 5,
  interior .b41472_34660Path 20 33 7,
  interior .b41472_34660Path 21 20 10,
  interior .b41472_34660Path 22 30 7,
  interior .b41472_34660Path 23 29 5,
  interior .b41472_19684Path 0 32 2,
  interior .b41472_19684Path 1 25 7,
  interior .b41472_19684Path 2 26 6,
  interior .b41472_33508Path 0 27 2,
  interior .b41472_10468Path 0 26 2,
  interior .b41472_10468Path 1 35 5,
  interior .b41472_10468Path 2 35 11,
  interior .b41472_10468Path 3 31 9,
  interior .b41472_10468Path 4 35 3,
  interior .b41472_10468Path 5 34 4,
  interior .b41472_10468Path 6 32 2,
  interior .b41472_10468Path 7 33 7,
  interior .b41472_10468Path 8 35 5,
  interior .b41472_10468Path 9 33 8,
  interior .b41472_10468Path 10 27 11]
def section495 : List GateData := [
  interior .b41472_10468Path 11 32 8,
  interior .b41472_10468Path 12 31 7,
  interior .b41472_10468Path 13 33 5,
  interior .b41472_10468Path 14 35 5,
  interior .b41472_31204Path 0 26 2,
  interior .b41472_31204Path 1 35 4,
  interior .b41472_31204Path 2 32 8,
  interior .b41472_31204Path 3 29 3,
  interior .b41472_31204Path 4 29 5,
  interior .b41472_31204Path 5 21 9,
  interior .b41472_31204Path 6 33 7,
  interior .b41472_31204Path 7 34 6,
  interior .b41472_31204Path 8 35 3,
  interior .b41472_31204Path 9 34 4,
  interior .b41472_31204Path 10 29 7,
  interior .b41472_31204Path 11 33 6,
  interior .b41472_31204Path 12 31 10,
  interior .b41472_31204Path 13 30 7,
  interior .b41472_31204Path 14 30 5,
  interior .b41472_31204Path 15 33 7,
  interior .b41472_31204Path 16 20 10,
  interior .b41472_31204Path 17 30 7,
  interior .b41472_31204Path 18 29 5,
  interior .b41472_12772Path 0 27 2,
  interior .b41472_26596Path 0 35 2,
  interior .b41472_26596Path 1 30 10,
  interior .b41472_26596Path 2 29 10,
  interior .b41472_26596Path 3 31 10,
  interior .b41472_26596Path 4 29 3,
  interior .b41472_26596Path 5 26 6,
  interior .b41472_40420Path 0 32 2,
  interior .b41472_40420Path 1 25 7,
  interior .b41472_40420Path 2 32 5,
  interior .b41472_40420Path 3 31 5,
  interior .b41472_40420Path 4 23 12,
  interior .b41472_40420Path 5 32 8,
  interior .b41472_40420Path 6 26 6,
  direct 31129325362 19327352832 31 2 .gate0,
  direct 102956847922 57982058496 31 3 .gate1,
  direct 64302142258 57982058496 31 3 .gate2,
  direct 132185465650 77309411328 33 2 .gate3,
  direct 810292663090 463856467968 34 3 .gate4,
  direct 14296163122 9663676416 30 2 .gate5,
  direct 655673840434 463856467968 34 3 .gate6,
  direct 83629495090 57982058496 31 3 .gate7,
  direct 501055017778 463856467968 34 3 .gate8,
  direct 678889313074 463856467968 34 3 .gate9,
  direct 833508135730 463856467968 34 3 .gate10,
  direct 524270490418 463856467968 34 3 .gate11,
  direct 136054711090 77309411328 33 2 .gate12]
def gates := section0 ++ section55 ++ section110 ++ section165 ++ section220 ++ section275 ++ section330 ++ section385 ++ section440 ++ section495

theorem gate_count : gates.length=545 := by decide +kernel
theorem gate_table : gates.all (fun g => decide (GateOK g))=true := by decide +kernel
theorem gate_ok (g : GateData) (h : g ∈ gates) : GateOK g :=
  of_decide_eq_true (List.all_eq_true.mp gate_table g h)
#print axioms gate_table

/-- Coordinates in the entire affordable cone above a gate. The third
coordinate is capped AFTER multiplying the slope by the extra power of two. -/
structure Code where
  g : GateData
  mem : g ∈ gates
  n : Fin ((cap*A-1-g.x)/g.m+1)
  i : Fin (Nat.log 2 (cap*M/g.m)+1)
  j : Fin (Nat.log 3 (cap*M/(g.m*2^i.val))+1)

def Code.a (w : Code) := w.g.x+w.g.m*w.n.val
def Code.s (w : Code) := w.g.m*2^w.i.val*3^w.j.val
def Code.P (w : Code) := w.g.p+w.i.val
def Code.Q (w : Code) := w.g.q+w.j.val
def Code.form (w : Code) : Form := ⟨w.a,w.s,w.P⟩

def TicketOK (w : Code) : Prop :=
  0<w.a ∧ w.s=2^w.P*3^w.Q ∧ Clean w.a w.s ∧ w.a%9=1 ∧ w.s%9=0 ∧
  w.g.p≤w.P ∧ w.g.q≤w.Q ∧ w.a%w.g.m=w.g.x%w.g.m ∧ w.s%w.g.m=0 ∧
  w.g.x≤w.a ∧ w.a<cap*A ∧ w.s≤cap*M

theorem scale_le {s b c i : ℕ} (ps : 0<s) (fits : s≤c) (pb : 0<b)
    (hi : i ≤ Nat.log b (c/s)) : s*b^i ≤ c := by
  have h := (Nat.pow_le_pow_right pb hi).trans
    (Nat.pow_log_le_self b (Nat.div_pos fits ps).ne')
  exact (Nat.mul_le_mul_left s h).trans (Nat.mul_div_le c s)

theorem avoids_lift {x m s n d r : ℕ} (ok : Avoids x m d r) (div : m ∣ s) :
    Avoids (x+m*n) s d r := by
  have g := Nat.gcd_dvd_left m d
  have g' := Nat.dvd_gcd (g.trans div) (Nat.gcd_dvd_right m d)
  intro hit
  have lift := congrArg (fun z => z%(Nat.gcd m d)) hit
  apply ok
  rw [Nat.mod_mod_of_dvd _ g',Nat.mod_mod_of_dvd _ g',Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (g.mul_right n),Nat.add_zero,Nat.mod_mod] at lift
  exact lift

theorem ticket (w : Code) : TicketOK w := by
  obtain ⟨px,hm,clean,hx,hs⟩ := gate_ok w.g w.mem
  have pm : 0<w.g.m := by rw [hm];positivity
  have div : w.g.m ∣ w.s := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have ax : w.a%w.g.m=w.g.x%w.g.m := Nat.add_mul_mod_self_left _ _ _
  obtain ⟨a,b,h₁,h₂,h₃,h₄⟩:=clean
  have ra : w.a%2304=2098 := by
    rw [← Nat.mod_mod_of_dvd w.a (Nat.dvd_of_mod_eq_zero b),ax,
      Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero b),a]
  have rs : w.s%2304=0 := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero b).trans div)
  have ha : w.g.x≤w.a := Nat.le_add_right _ _
  refine ⟨px.trans_le ha,?_,⟨ra,rs,avoids_lift h₁ div,avoids_lift h₂ div,
    avoids_lift h₃ div,avoids_lift h₄ div⟩,by omega,by omega,Nat.le_add_right _ _,
    Nat.le_add_right _ _,ax,Nat.mod_eq_zero_of_dvd div,ha,?_,?_⟩
  · unfold Code.s Code.P Code.Q
    refine (congrArg (fun m => m*2^w.i.val*3^w.j.val) hm).trans ?_
    rw [pow_add,pow_add];ring
  · have hn := (Nat.le_div_iff_mul_le pm).mp (Nat.le_of_lt_succ w.n.isLt)
    rw [Nat.mul_comm] at hn
    unfold Code.a
    omega
  · have hi := scale_le pm hs (b:=2) (by decide) (Nat.le_of_lt_succ w.i.isLt)
    exact scale_le (by positivity) hi (b:=3) (by decide) (Nat.le_of_lt_succ w.j.isLt)

theorem price (w : Code) (u : ℕ) : value w.form u < cap * B u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ha,hs⟩:=ticket w
  unfold B
  rw [Nat.mul_add,← Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le ha (Nat.mul_le_mul_right _ hs)

theorem wallet_tickets (W : List Code) :
    ∀ w ∈ W, TicketOK w ∧ ∀ u, value w.form u < cap * B u :=
  fun w _ => ⟨ticket w,price w⟩

theorem floor_at (w : Code) (u : ℕ) : Floor LowDonors (value w.form u) := by
  have h : value w.form u =
      w.g.x+w.g.m*(w.n.val+2^w.i.val*3^w.j.val*u) := by
    change w.a+w.s*u=_
    unfold Code.a Code.s
    ring
  rw [h]
  exact w.g.license _

#print axioms wallet_tickets
#print axioms floor_at

/-- Every raw offset and two exponent increments within the two endpoint
budgets have an exact code. The order in an input list is unrestricted. -/
theorem encode {g : GateData} (mem : g ∈ gates) (n i j : ℕ)
    (a : g.x+g.m*n < cap*A) (s : g.m*2^i*3^j ≤ cap*M) :
    ∃ w : Code, w.g = g ∧ w.a = g.x+g.m*n ∧ w.s = g.m*2^i*3^j ∧
      w.P=g.p+i ∧ w.Q=g.q+j := by
  have gm := (gate_ok g mem).2.1
  have hp : 0<g.m := by rw [gm];positivity
  have hn : n ≤ (cap*A-1-g.x)/g.m := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.mul_comm]
    omega
  have hi : i ≤ Nat.log 2 (cap*M/g.m) := by
    apply Nat.le_log_of_pow_le (by decide)
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [Nat.mul_comm]
    exact (Nat.le_mul_of_pos_right _ (by positivity : 0<3^j)).trans s
  have hj : j ≤ Nat.log 3 (cap*M/(g.m*2^i)) := by
    apply Nat.le_log_of_pow_le (by decide)
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rwa [Nat.mul_comm]
  exact ⟨⟨g,mem,⟨n,Nat.lt_succ_of_le hn⟩,⟨i,Nat.lt_succ_of_le hi⟩,
      ⟨j,Nat.lt_succ_of_le hj⟩⟩,rfl,rfl,rfl,rfl,rfl⟩
#print axioms encode

/-- Gate table interface. Each entry of the actual table comes with a
constructor of PathData or Donors, without a table membership axiom. -/
def G1 : Prop := ∀ g ∈ gates, ∀ n, Floor LowDonors (g.x+g.m*n)
theorem gates_valid : G1 := fun g _ => g.license

def pool (W : List Code) := (W.map Code.form).toArray
def Inv (P : ℕ → Prop) := ∀ x, P x ↔ P (shortcutStep x)
def Fund (W : List Code) (P : ℕ → Prop) (u : ℕ) :=
  ∀ w ∈ W, Q P (value w.form u)

structure Leaf where
  r : ℕ
  d : ℕ
  word : List ℕ
  deriving DecidableEq

def Joined (W : List Code) (l : Leaf) :=
  NativeUpperPathAPI.check (pool W) l.r l.d (upper buyer) buyer l.word = true

def F1 (W : List Code) :=
  ∀ (P : ℕ → Prop), Inv P → ∀ (l : Leaf), Joined W l →
    ∀ u, u%2^l.d=l.r → Fund W P u → Q P (B u)

theorem graph_sound (W : List Code) : F1 W := by
  intro P inv l ok u addr fund
  have h : NativeUpperPathAPI.Wallet (pool W) P u := by
    intro i
    change 0 < (pool W)[i.val].a ∧ Q P (value (pool W)[i.val] u)
    have mem : (pool W)[i.val] ∈ W.map Code.form := by
      simpa only [pool,List.mem_toArray] using Array.getElem_mem (xs:=pool W) i.isLt
    obtain ⟨w,hw,eq⟩:=List.mem_map.mp mem
    rw [←eq]
    exact ⟨(ticket w).1,fund w hw⟩
  have e : l.r+2^l.d*(u/2^l.d)=u := by rw [←addr,Nat.mod_add_div]
  have bud : NativeUpperPathAPI.Wallet (pool W) P (l.r+2^l.d*(u/2^l.d)) := by rwa [e]
  have p := NativeUpperPathAPI.chain (f:=buyer) (g:=upper buyer)
    (path:=l.word) (r:=l.r) (h:=l.d) inv ok _ bud
  rw [e,NativeUpperPathAPI.upper_value (by decide : 0<buyer.a)] at p
  exact p

/-- Fee cap for the actual lower helper, and exact Shield price for the caller. -/
def Fee (old : ℕ → ℕ) (K : ℕ) :=
  ∀ c, c%2304=2098 → (c%2304 ≠ 1522 ∧ c%4608 ≠ 370 ∧
    c%9216 ≠ 2674 ∧ c%9437184 ≠ 6010930) → Floor LowDonors c → old c ≤ K*c
def P1 (old : ℕ → ℕ) (K : ℕ) :=
  ∀ u, Shield (B u) → old (B u) = K*(cap*B u)

theorem avoid {x s d r : ℕ} (h : Avoids x s d r) (u : ℕ) : (x+s*u)%d≠r := by
  intro e
  apply h
  have dv := Nat.gcd_dvd_right s d
  rw [←e,Nat.mod_mod_of_dvd _ dv,Nat.add_mod,Nat.mod_eq_zero_of_dvd
    ((Nat.gcd_dvd_left s d).mul_right u),Nat.add_zero,Nat.mod_mod]

theorem translate {x s m r : ℕ} (a : x%m=r) (b : s%m=0) (u : ℕ) :
    (x+s*u)%m=r := by
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero b).mul_right u),
    Nat.add_zero,Nat.mod_mod,a]

theorem affordable {old : ℕ → ℕ} {K : ℕ} (pk : 0<K) (gate : G1)
    (fee : Fee old K) (p1 : P1 old K) (W : List Code)
    {P : ℕ → Prop} {u : ℕ} (sh : Shield (B u))
    (below : Row314CommonRank.Below old P (B u)) : Fund W P u := by
  intro w _
  obtain ⟨pos,_,⟨a,b,t₁,t₂,t₃,t₄⟩,a9,s9,_⟩:=ticket w
  have fl : Floor LowDonors (w.a+w.s*u) := by
    have eq : w.a+w.s*u = w.g.x+w.g.m*(w.n.val+2^w.i.val*3^w.j.val*u) := by
      unfold Code.a Code.s
      ring
    rw [eq]
    exact gate w.g w.mem _
  have small := fee _ (translate a b u)
    ⟨avoid t₁ u,avoid t₂ u,avoid t₃ u,avoid t₄ u⟩ fl
  apply below _ (Nat.add_pos_left pos _) (translate a9 s9 u)
  rw [p1 u sh]
  exact small.trans_lt (Nat.mul_lt_mul_of_pos_left (price w u) pk)
#print axioms graph_sound
#print axioms affordable

/-- The part of the residue table covered by one leaf. -/
def cell (N : ℕ) (l : Leaf) : Finset ℕ :=
  (Finset.range (2^(N-l.d))).image fun t => l.r+2^l.d*t

theorem cell_size (N : ℕ) (l : Leaf) : (cell N l).card=2^(N-l.d) := by
  unfold cell
  rw [Finset.card_image_of_injective,Finset.card_range]
  intro a b e
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^l.d) (Nat.add_left_cancel e)

theorem cell_bounds {N x : ℕ} {l : Leaf} (d : l.d≤N) (r : l.r<2^l.d)
    (h : x ∈ cell N l) : x<2^N ∧ x%2^l.d=l.r := by
  obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp h
  have bound : t+1≤2^(N-l.d) := Finset.mem_range.mp ht
  refine ⟨?_,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt r]⟩
  calc
    l.r+2^l.d*t < 2^l.d+2^l.d*t := Nat.add_lt_add_right r _
    _ = 2^l.d*(t+1) := by ring
    _ ≤ 2^l.d*2^(N-l.d) := Nat.mul_le_mul_left _ bound
    _ = 2^N := by rw [←pow_add,Nat.add_sub_of_le d]

/-- Finite interface. Residuals count one class each. A Kraft sum alone
does not exclude duplicate classes, so the two disjointness tests matter. -/
structure F2 (W : List Code) (N : ℕ) (leaves : Finset Leaf) (residual : Finset ℕ) : Prop where
  valid : ∀ l ∈ leaves, l.d≤N ∧ l.r<2^l.d ∧ Joined W l
  small : residual ⊆ Finset.range (2^N)
  unique : (leaves : Set Leaf).PairwiseDisjoint (cell N)
  separate : Disjoint (leaves.biUnion (cell N)) residual
  kraft : (∑ l ∈ leaves, 2^(N-l.d)) + residual.card = 2^N

theorem covering {W : List Code} {N : ℕ} {leaves : Finset Leaf} {residual : Finset ℕ}
    (c : F2 W N leaves residual) {u : ℕ} (out : u%2^N ∉ residual) :
    ∃ l ∈ leaves, Joined W l ∧ u%2^l.d=l.r := by
  have eq : leaves.biUnion (cell N) ∪ residual = Finset.range (2^N) := by
    apply Finset.eq_of_subset_of_card_le
    · apply Finset.union_subset _ c.small
      intro x hx
      obtain ⟨l,hl,mem⟩:=Finset.mem_biUnion.mp hx
      obtain ⟨d,r,_⟩:=c.valid l hl
      exact Finset.mem_range.mpr (cell_bounds d r mem).1
    · rw [Finset.card_range,Finset.card_union_of_disjoint c.separate,
        Finset.card_biUnion c.unique]
      simpa only [cell_size] using c.kraft.ge
  have hit : u%2^N ∈ leaves.biUnion (cell N) ∪ residual := by
    rw [eq]
    exact Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
  obtain ⟨l,hl,mem⟩:=Finset.mem_biUnion.mp ((Finset.mem_union.mp hit).resolve_right out)
  obtain ⟨d,r,j⟩:=c.valid l hl
  refine ⟨l,hl,j,?_⟩
  exact (Nat.mod_mod_of_dvd u (pow_dvd_pow 2 d)).symm.trans (cell_bounds d r mem).2

theorem pay {old : ℕ → ℕ} {K : ℕ} (pk : 0<K) (fee : Fee old K)
    {W : List Code} {N : ℕ} {leaves : Finset Leaf} {residual : Finset ℕ}
    (gate : G1) (paths : F1 W) (c : F2 W N leaves residual) (p1 : P1 old K)
    {P : ℕ → Prop} (inv : Inv P) {u : ℕ} (out : u%2^N ∉ residual)
    (sh : Shield (B u)) (below : Row314CommonRank.Below old P (B u)) :
    Q P (B u) := by
  obtain ⟨l,_,good,addr⟩:=covering c out
  exact paths P inv l good u addr (affordable pk gate fee p1 W sh below)
#print axioms covering
#print axioms pay

/-! Specialization to the public original price. -/
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open Row314CriticalOriginal (old)
open Row314CostedPointed (K)

theorem old_fee : Fee old K := by
  intro c h free fl
  apply Row314PositiveFloor.cap
  refine ⟨h,?_,fl⟩
  unfold Row314OwnThreeFourFive.Raised
  rintro (a|a|a|a)
  · exact free.1 a
  · exact free.2.1 a
  · exact free.2.2.1 a
  · exact free.2.2.2 a

theorem old_shield : P1 old K := by
  intro u
  have eq : B u = K24GateRayChartPrice.B (25+27*u) := by
    unfold B A M K24GateRayChartPrice.B
    ring
  rw [eq]
  exact K24GateRayChartPrice.shield_price Extra (25+27*u)

theorem pay_old {W : List Code} {leaves : Finset Leaf} {residual : Finset ℕ}
    (gate : G1) (paths : F1 W) (c : F2 W 34 leaves residual) (p1 : P1 old K)
    {P : ℕ → Prop} (inv : Inv P) {u : ℕ} (out : u%2^34 ∉ residual)
    (sh : Shield (B u)) (below : Row314CommonRank.Below old P (B u)) :
    Q P (B u) :=
  pay (Nat.succ_pos _) old_fee gate paths c p1 inv out sh below

/-- Only the actual finite replay is required. No assertion that the
residual is empty or that any specific external file is this list. -/
theorem residual_step {W : List Code} {leaves : Finset Leaf} {residual : Finset ℕ}
    (c : F2 W 34 leaves residual) {P : ℕ → Prop} (inv : Inv P)
    {u : ℕ} (out : u%2^34 ∉ residual) (sh : Shield (B u))
    (below : Row314CommonRank.Below old P (B u)) : Q P (B u) :=
  pay_old gates_valid (graph_sound W) c old_shield inv out sh below

#print axioms pay_old
#print axioms residual_step

end
end CollatzConjecture.K24Tickets
