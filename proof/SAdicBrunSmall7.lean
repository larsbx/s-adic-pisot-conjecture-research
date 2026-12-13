import SAdicBrunBlockBase
namespace BrunBlock
def chunk7 : List (Int × Int × Int) := [(2,-1,-2),(2,-1,-1),(2,0,-3),(2,0,-2),(2,1,-3),(2,2,-3)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem chunk7_ok : candidateCheck chunk7 = true := by decide
#print axioms chunk7_ok
end BrunBlock
