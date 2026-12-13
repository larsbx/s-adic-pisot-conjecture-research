import SAdicBrunBlockBase
namespace BrunBlock
def chunk2 : List (Int × Int × Int) := [(-1,1,1),(-1,1,2),(-1,2,1),(-1,3,0),(0,-3,2),(0,-3,3)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem chunk2_ok : candidateCheck chunk2 = true := by decide
#print axioms chunk2_ok
end BrunBlock
