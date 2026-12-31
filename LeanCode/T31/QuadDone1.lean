module
public import T31.QuadBatch
public import T31.Certificates.QuadK.QuadK1_0
public import T31.Certificates.QuadK.QuadK1_1
public import T31.Certificates.QuadK.QuadK1_2
public import T31.Certificates.QuadK.QuadK1_3
public import T31.Certificates.QuadK.QuadK1_4
public import T31.Certificates.QuadK.QuadK1_5
public import T31.Certificates.QuadK.QuadK1_6
public import T31.Certificates.QuadK.QuadK1_7
public import T31.Certificates.QuadK.QuadK1_8
public import T31.Certificates.QuadK.QuadK1_9
public import T31.Certificates.QuadK.QuadK1_10
public import T31.Certificates.QuadK.QuadK1_11
public import T31.Certificates.QuadK.QuadK1_12

@[expose] public section
namespace T31.Quad
theorem covered1 : Covered kind1 := by
  intro a ha
  simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good1_0_0
      · exact batch_sound good1_0_1
      · exact batch_sound good1_0_2
      · exact batch_sound good1_0_3
      · exact batch_sound good1_0_4
      · exact batch_sound good1_0_5
      · exact batch_sound good1_0_6
      · exact batch_sound good1_0_7
      · exact batch_sound good1_0_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good1_1_0
      · exact batch_sound good1_1_1
      · exact batch_sound good1_1_2
      · exact batch_sound good1_1_3
      · exact batch_sound good1_1_4
      · exact batch_sound good1_1_5
      · exact batch_sound good1_1_6
      · exact batch_sound good1_1_7
      · exact batch_sound good1_1_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good1_2_0
      · exact batch_sound good1_2_1
      · exact batch_sound good1_2_2
      · exact batch_sound good1_2_3
      · exact batch_sound good1_2_4
      · exact batch_sound good1_2_5
      · exact batch_sound good1_2_6
      · exact batch_sound good1_2_7
      · exact batch_sound good1_2_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good1_3_0
      · exact batch_sound good1_3_1
      · exact batch_sound good1_3_2
      · exact batch_sound good1_3_3
      · exact batch_sound good1_3_4
      · exact batch_sound good1_3_5
      · exact batch_sound good1_3_6
      · exact batch_sound good1_3_7
      · exact batch_sound good1_3_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good1_4_0
      · exact batch_sound good1_4_1
      · exact batch_sound good1_4_2
      · exact batch_sound good1_4_3
      · exact batch_sound good1_4_4
      · exact batch_sound good1_4_5
      · exact batch_sound good1_4_6
      · exact batch_sound good1_4_7
      · exact batch_sound good1_4_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good1_5_0
      · exact batch_sound good1_5_1
      · exact batch_sound good1_5_2
      · exact batch_sound good1_5_3
      · exact batch_sound good1_5_4
      · exact batch_sound good1_5_5
      · exact batch_sound good1_5_6
      · exact batch_sound good1_5_7
      · exact batch_sound good1_5_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good1_6_0
      · exact batch_sound good1_6_1
      · exact batch_sound good1_6_2
      · exact batch_sound good1_6_3
      · exact batch_sound good1_6_4
      · exact batch_sound good1_6_5
      · exact batch_sound good1_6_6
      · exact batch_sound good1_6_7
      · exact batch_sound good1_6_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good1_7_0
      · exact batch_sound good1_7_1
      · exact batch_sound good1_7_2
      · exact batch_sound good1_7_3
      · exact batch_sound good1_7_4
      · exact batch_sound good1_7_5
      · exact batch_sound good1_7_6
      · exact batch_sound good1_7_7
      · exact batch_sound good1_7_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good1_8_0
      · exact batch_sound good1_8_1
      · exact batch_sound good1_8_2
      · exact batch_sound good1_8_3
      · exact batch_sound good1_8_4
      · exact batch_sound good1_8_5
      · exact batch_sound good1_8_6
      · exact batch_sound good1_8_7
      · exact batch_sound good1_8_8
end T31.Quad

-- The local theorem audit includes private lemmas.
