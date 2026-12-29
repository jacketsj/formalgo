import Engine.FixedGridSamplerWord
import Engine.NaturalMassForestWord

/-! The top draw can select a price, a direct block or one of the
compact columns. The first compact-column entry has zero mass, so it
must be skipped. The second tree has zero total and the forest contains
an unrelated leading cell. -/
namespace FixedGridSamplerTest
open Engine.FixedGrid.Storage
open Engine.NaturalMassTree

#machine_check Forest.selectAtCompiled
#machine_check sampleCompiled

private def tables : SamplerTables :=
  ([(0,3,1,2,4),(3,1,9,0,1)], [0,1,2,1],
    [999,0,5,2,3,0,2,3,0,0,0])

private def top : TopTree :=
  (3,8,[0,10,5,5,2,3,5,0,2,0,3,0,1,4,0,0])

example : sample ((2,3),tables,top,(12,12,2),(0,11)) = 0 := by rfl
example : sample ((2,3),tables,top,(12,12,2),(2,0)) = 2 := by rfl
example : sample ((2,3),tables,top,(12,12,2),(6,0)) = 3 := by rfl
example : sample ((2,3),tables,top,(12,12,2),(6,11)) = 4 := by rfl
example : sample ((2,3),tables,top,(12,12,2),(10,0)) = 5 := by rfl
example : columnPick ((2,3),tables,1,12,0,2) = 5 := by rfl

end FixedGridSamplerTest
