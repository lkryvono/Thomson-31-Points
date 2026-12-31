module
public import T31.QuadBatch
public import T31.Certificates.QuadK.QuadK2_0
public import T31.Certificates.QuadK.QuadK2_1
public import T31.Certificates.QuadK.QuadK2_2
public import T31.Certificates.QuadK.QuadK2_3
public import T31.Certificates.QuadK.QuadK2_4
public import T31.Certificates.QuadK.QuadK2_5
public import T31.Certificates.QuadK.QuadK2_6
public import T31.Certificates.QuadK.QuadK2_7

@[expose] public section
namespace T31.Quad
theorem covered2 : Covered kind2 := by
  intro a ha
  simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good2_0_0
      · exact batch_sound good2_0_1
      · exact batch_sound good2_0_2
      · exact batch_sound good2_0_3
      · exact batch_sound good2_0_4
      · exact batch_sound good2_0_5
      · exact batch_sound good2_0_6
      · exact batch_sound good2_0_7
      · exact batch_sound good2_0_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good2_1_0
      · exact batch_sound good2_1_1
      · exact batch_sound good2_1_2
      · exact batch_sound good2_1_3
      · exact batch_sound good2_1_4
      · exact batch_sound good2_1_5
      · exact batch_sound good2_1_6
      · exact batch_sound good2_1_7
      · exact batch_sound good2_1_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good2_2_0
      · exact batch_sound good2_2_1
      · exact batch_sound good2_2_2
      · exact batch_sound good2_2_3
      · exact batch_sound good2_2_4
      · exact batch_sound good2_2_5
      · exact batch_sound good2_2_6
      · exact batch_sound good2_2_7
      · exact batch_sound good2_2_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good2_3_0
      · exact batch_sound good2_3_1
      · exact batch_sound good2_3_2
      · exact batch_sound good2_3_3
      · exact batch_sound good2_3_4
      · exact batch_sound good2_3_5
      · exact batch_sound good2_3_6
      · exact batch_sound good2_3_7
      · exact batch_sound good2_3_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good2_4_0
      · exact batch_sound good2_4_1
      · exact batch_sound good2_4_2
      · exact batch_sound good2_4_3
      · exact batch_sound good2_4_4
      · exact batch_sound good2_4_5
      · exact batch_sound good2_4_6
      · exact batch_sound good2_4_7
      · exact batch_sound good2_4_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good2_5_0
      · exact batch_sound good2_5_1
      · exact batch_sound good2_5_2
      · exact batch_sound good2_5_3
      · exact batch_sound good2_5_4
      · exact batch_sound good2_5_5
      · exact batch_sound good2_5_6
      · exact batch_sound good2_5_7
      · exact batch_sound good2_5_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good2_6_0
      · exact batch_sound good2_6_1
      · exact batch_sound good2_6_2
      · exact batch_sound good2_6_3
      · exact batch_sound good2_6_4
      · exact batch_sound good2_6_5
      · exact batch_sound good2_6_6
      · exact batch_sound good2_6_7
      · exact batch_sound good2_6_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good2_7_0
      · exact batch_sound good2_7_1
      · exact batch_sound good2_7_2
      · exact batch_sound good2_7_3
      · exact batch_sound good2_7_4
      · exact batch_sound good2_7_5
      · exact batch_sound good2_7_6
      · exact batch_sound good2_7_7
      · exact batch_sound good2_7_8
  ·   intro a ha
      simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact batch_sound good2_8_0
      · exact batch_sound good2_8_1
      · exact batch_sound good2_8_2
      · exact batch_sound good2_8_3
      · exact batch_sound good2_8_4
      · exact batch_sound good2_8_5
      · exact batch_sound good2_8_6
      · exact batch_sound good2_8_7
      · exact batch_sound good2_8_8
end T31.Quad

-- The local theorem audit includes private lemmas.
