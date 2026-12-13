import SAdicBrunBlockBase
namespace BrunBlock
def chunk1 : List (Int × Int × Int) := [(-2,3,1),(-2,3,2),(-1,-2,3),(-1,-1,3),(-1,0,2),(-1,0,3)]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem chunk1_ok : candidateCheck chunk1 = true := by decide
#print axioms chunk1_ok
end BrunBlock
