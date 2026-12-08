-- trureturing-ref: b89bb4cfce96ac716857dc8d6ff588befbf65ffd
import Target
import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFamilies

theorem wishpool_solution : wishpool_target_prop := by
  intro p hp
  exact
    (D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFamilies.fiveNode_minimum_lengths_ge_six hp).1
