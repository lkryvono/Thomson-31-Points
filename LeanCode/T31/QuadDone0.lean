module
public import T31.QuadBatch
public import T31.Certificates.QuadK.QuadK0_0
public import T31.Certificates.QuadK.QuadK0_1
public import T31.Certificates.QuadK.QuadK0_2
public import T31.Certificates.QuadK.QuadK0_3
public import T31.Certificates.QuadK.QuadK0_4
public import T31.Certificates.QuadK.QuadK0_5
public import T31.Certificates.QuadK.QuadK0_6
public import T31.Certificates.QuadK.QuadK0_7
public import T31.Certificates.QuadK.QuadK0_8
public import T31.Certificates.QuadK.QuadK0_9

@[expose] public section
namespace T31.Quad
theorem covered0 : Covered kind0 := by
  intro a ha
  simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good0_0_0
      · exact batch_sound good0_0_1
      · exact batch_sound good0_0_2
      · exact batch_sound good0_0_3
      · exact batch_sound good0_0_4
      · exact batch_sound good0_0_5
      · exact batch_sound good0_0_6
      · exact batch_sound good0_0_7
      · exact batch_sound good0_0_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good0_1_0
      · exact batch_sound good0_1_1
      · exact batch_sound good0_1_2
      · exact batch_sound good0_1_3
      · exact batch_sound good0_1_4
      · exact batch_sound good0_1_5
      · exact batch_sound good0_1_6
      · exact batch_sound good0_1_7
      · exact batch_sound good0_1_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good0_2_0
      · exact batch_sound good0_2_1
      · exact batch_sound good0_2_2
      · exact batch_sound good0_2_3
      · exact batch_sound good0_2_4
      · exact batch_sound good0_2_5
      · exact batch_sound good0_2_6
      · exact batch_sound good0_2_7
      · exact batch_sound good0_2_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good0_3_0
      · exact batch_sound good0_3_1
      · exact batch_sound good0_3_2
      · exact batch_sound good0_3_3
      · exact batch_sound good0_3_4
      · exact batch_sound good0_3_5
      · exact batch_sound good0_3_6
      · exact batch_sound good0_3_7
      · exact batch_sound good0_3_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good0_4_0
      · exact batch_sound good0_4_1
      · exact batch_sound good0_4_2
      · exact batch_sound good0_4_3
      · exact batch_sound good0_4_4
      · exact batch_sound good0_4_5
      · exact batch_sound good0_4_6
      · exact batch_sound good0_4_7
      · exact batch_sound good0_4_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good0_5_0
      · exact batch_sound good0_5_1
      · exact batch_sound good0_5_2
      · exact batch_sound good0_5_3
      · exact batch_sound good0_5_4
      · exact batch_sound good0_5_5
      · exact batch_sound good0_5_6
      · exact batch_sound good0_5_7
      · exact batch_sound good0_5_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good0_6_0
      · exact batch_sound good0_6_1
      · exact batch_sound good0_6_2
      · exact batch_sound good0_6_3
      · exact batch_sound good0_6_4
      · exact batch_sound good0_6_5
      · exact batch_sound good0_6_6
      · exact batch_sound good0_6_7
      · exact batch_sound good0_6_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good0_7_0
      · exact batch_sound good0_7_1
      · exact batch_sound good0_7_2
      · exact batch_sound good0_7_3
      · exact batch_sound good0_7_4
      · exact batch_sound good0_7_5
      · exact batch_sound good0_7_6
      · exact batch_sound good0_7_7
      · exact batch_sound good0_7_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good0_8_0
      · exact batch_sound good0_8_1
      · exact batch_sound good0_8_2
      · exact batch_sound good0_8_3
      · exact batch_sound good0_8_4
      · exact batch_sound good0_8_5
      · exact batch_sound good0_8_6
      · exact batch_sound good0_8_7
      · exact batch_sound good0_8_8
end T31.Quad

-- The local theorem audit includes private lemmas.
