module
public import T31.QuadBatch
public import T31.Certificates.QuadK.QuadK3_0
public import T31.Certificates.QuadK.QuadK3_1
public import T31.Certificates.QuadK.QuadK3_2
public import T31.Certificates.QuadK.QuadK3_3
public import T31.Certificates.QuadK.QuadK3_4
public import T31.Certificates.QuadK.QuadK3_5
public import T31.Certificates.QuadK.QuadK3_6
public import T31.Certificates.QuadK.QuadK3_7
public import T31.Certificates.QuadK.QuadK3_8
public import T31.Certificates.QuadK.QuadK3_9
public import T31.Certificates.QuadK.QuadK3_10
public import T31.Certificates.QuadK.QuadK3_11
public import T31.Certificates.QuadK.QuadK3_12
public import T31.Certificates.QuadK.QuadK3_13

@[expose] public section
namespace T31.Quad
theorem covered3 : Covered kind3 := by
  intro a ha
  simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good3_0_0
      · exact batch_sound good3_0_1
      · exact batch_sound good3_0_2
      · exact batch_sound good3_0_3
      · exact batch_sound good3_0_4
      · exact batch_sound good3_0_5
      · exact batch_sound good3_0_6
      · exact batch_sound good3_0_7
      · exact batch_sound good3_0_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good3_1_0
      · exact batch_sound good3_1_1
      · exact batch_sound good3_1_2
      · exact batch_sound good3_1_3
      · exact batch_sound good3_1_4
      · exact batch_sound good3_1_5
      · exact batch_sound good3_1_6
      · exact batch_sound good3_1_7
      · exact batch_sound good3_1_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good3_2_0
      · exact batch_sound good3_2_1
      · exact batch_sound good3_2_2
      · exact batch_sound good3_2_3
      · exact batch_sound good3_2_4
      · exact batch_sound good3_2_5
      · exact batch_sound good3_2_6
      · exact batch_sound good3_2_7
      · exact batch_sound good3_2_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good3_3_0
      · exact batch_sound good3_3_1
      · exact batch_sound good3_3_2
      · exact batch_sound good3_3_3
      · exact batch_sound good3_3_4
      · exact batch_sound good3_3_5
      · exact batch_sound good3_3_6
      · exact batch_sound good3_3_7
      · exact batch_sound good3_3_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good3_4_0
      · exact batch_sound good3_4_1
      · exact batch_sound good3_4_2
      · exact batch_sound good3_4_3
      · exact batch_sound good3_4_4
      · exact batch_sound good3_4_5
      · exact batch_sound good3_4_6
      · exact batch_sound good3_4_7
      · exact batch_sound good3_4_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good3_5_0
      · exact batch_sound good3_5_1
      · exact batch_sound good3_5_2
      · exact batch_sound good3_5_3
      · exact batch_sound good3_5_4
      · exact batch_sound good3_5_5
      · exact batch_sound good3_5_6
      · exact batch_sound good3_5_7
      · exact batch_sound good3_5_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good3_6_0
      · exact batch_sound good3_6_1
      · exact batch_sound good3_6_2
      · exact batch_sound good3_6_3
      · exact batch_sound good3_6_4
      · exact batch_sound good3_6_5
      · exact batch_sound good3_6_6
      · exact batch_sound good3_6_7
      · exact batch_sound good3_6_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good3_7_0
      · exact batch_sound good3_7_1
      · exact batch_sound good3_7_2
      · exact batch_sound good3_7_3
      · exact batch_sound good3_7_4
      · exact batch_sound good3_7_5
      · exact batch_sound good3_7_6
      · exact batch_sound good3_7_7
      · exact batch_sound good3_7_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good3_8_0
      · exact batch_sound good3_8_1
      · exact batch_sound good3_8_2
      · exact batch_sound good3_8_3
      · exact batch_sound good3_8_4
      · exact batch_sound good3_8_5
      · exact batch_sound good3_8_6
      · exact batch_sound good3_8_7
      · exact batch_sound good3_8_8
end T31.Quad

-- The local theorem audit includes private lemmas.
