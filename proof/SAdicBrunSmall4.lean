import SAdicBrunBlockBase
namespace BrunBlock
def chunk4 : List (Int × Int × Int) := [(0,2,-1),(0,2,0),(0,3,-2),(0,3,-1),(1,-3,1),(1,-3,2)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem chunk4_ok : candidateCheck chunk4 = true := by decide
#print axioms chunk4_ok
end BrunBlock
