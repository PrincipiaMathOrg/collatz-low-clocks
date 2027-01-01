import Collatz.Community.Ledger.WalletFixedShellProjection
namespace CollatzConjecture.WalletFixedShellSelf
set_option exponentiation.threshold 1000
set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

def rawSlope : ℚ:=3^130/2^200
def source : ℚ:=5*2^199/3^130-112
def oslope : ℚ:=146767085568/3^26
def owner (y : ℚ) : ℚ:=139530216754+oslope*(y-2416530168341)
def probe : ℚ:=(615426759683765174224081259+2*3^56)/2^78
def W : ℚ:=(3^130*(probe+112)/2^199-5)/2
def L : ℚ:=2^228/3^151

theorem positivity_room : 1/W+278/(2*(L*W))<1 :=by norm_num [W,L,probe]
theorem source_projection : (3^130*(source+112)/2^199-7)/2=(-1:ℚ) :=by norm_num [source]
theorem relative_fee : 2^28/3^21/rawSlope=L :=by norm_num [L,rawSlope]

def residue : ℕ:=3232872352756527959763574604162698644268390098019836864831573103203953
def signedPort : ℚ:=3777-2^14*(residue:ℚ)/3^147
def slopePort : ℚ:=rawSlope*(2^226/3^147)
theorem origin : signedPort=9*owner source-1 :=by norm_num [signedPort,residue,owner,oslope,source]
theorem slope : slopePort=9*oslope :=by norm_num [slopePort,rawSlope,oslope]
theorem self (y : ℚ) : signedPort+slopePort*(y-source)=9*owner y-1 :=by
  rw [origin,slope]
  unfold owner
  ring

#print axioms positivity_room
#print axioms source_projection
#print axioms self
end CollatzConjecture.WalletFixedShellSelf
