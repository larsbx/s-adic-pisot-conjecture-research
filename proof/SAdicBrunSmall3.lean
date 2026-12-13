import SAdicBrunBlockBase
namespace BrunBlock
def chunk3 : List (Int × Int × Int) := [(0,-2,2),(0,-1,1),(0,-1,2),(0,0,0),(0,0,1),(0,1,0)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem chunk3_ok : candidateCheck chunk3 = true := by decide
#print axioms chunk3_ok
end BrunBlock
