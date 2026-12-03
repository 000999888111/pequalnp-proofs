import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_123628__k12_aux

private def appendWord (high low : Nat) : Nat := high * 2^64 + low
private def maskWord1 : Nat := (appendWord (1152921504607113217 * 2^8) 1152921504606847040)
private def maskWord3 : Nat := ((appendWord (17039361 * 2^44) 68719476737) * 2^12)
private def maskWord4 : Nat := ((appendWord 68157700 1152921504606846977) * 2^30)
private def maskWord5 : Nat := ((appendWord 72057868915834880 1170935903116328961) * 2^24)
private def maskWord8 : Nat := (appendWord (appendWord 65536 4611686293305294852) 1171217378093039617)
private def maskWord13 : Nat := (appendWord 201523392 3462145515300326403)
private def maskWord14 : Nat := (appendWord 201523392 3462145515301368828)
private def maskWord15 : Nat := ((appendWord 1125899973951748 281543696187393) * 2^30)
private def maskWord16 : Nat := (appendWord 1880884993 13866614069093494812)
private def maskWord17 : Nat := (appendWord 1880884993 13866614070107467804)
private def maskWord18 : Nat := ((appendWord 4612829514816291072 1153202979583561729) * 2^12)
private def maskWord19 : Nat := (appendWord 8598331400 144256063137513600)
private def maskWord20 : Nat := (appendWord 8598380535 18301643860788510848)
private def maskWord21 : Nat := (appendWord (appendWord 66560 1143492161044484) 1152925971373101057)
private def maskWord23 : Nat := ((appendWord 201523392 3462145515300326403) * 2^8)
private def maskWord25 : Nat := ((appendWord 66912192 3462145515300326403) * 2^8)
private def maskWord26 : Nat := (appendWord 67043328 1151795604700005375)
private def maskWord27 : Nat := (appendWord 2418280706 4652258036184813604)
private def maskWord28 : Nat := (appendWord 64684032 1111263208053670875)
private def maskWord29 : Nat := (appendWord 2480605442 5722988847592149979)
private def maskWord31 : Nat := (appendWord 17734058512 9520900167075897608)
private def maskWord32 : Nat := (appendWord 17734058543 8367979193971760392)
private def maskWord34 : Nat := (appendWord 34460500064 1731072757650163201)
private def maskWord35 : Nat := (appendWord 34460499872 1731069459112134145)
private def maskWord38 : Nat := (appendWord 14106637453 2542513112798677202)
private def maskWord40 : Nat := (appendWord 54573282445 2542513112798677202)
private def maskWord41 : Nat := (appendWord (appendWord 2197016 7027331075698876806) 1756832767833933856)
private def maskWord42 : Nat := (appendWord 6448748550 108192047353135200)
private def maskWord43 : Nat := (appendWord 6448748550 109106633795272800)
private def maskWord47 : Nat := ((appendWord 17592187109376 1152925902653358081) * 2^30)
private def maskWord50 : Nat := (appendWord (appendWord 16 4683743891638190340) 285941742964737)
private def maskWord55 : Nat := ((appendWord 1125904202874880 1152925902653358081) * 2^30)
private def maskWord56 : Nat := ((appendWord 4611703614909448448 18014398509486081) * 2^12)
private def maskWord58 : Nat := (appendWord (appendWord 16 4683743891638190340) 1152925971373101057)
private def maskWord62 : Nat := ((appendWord 4684869516734234884 1090519041) * 2^12)
private def maskWord64 : Nat := ((appendWord 72057594037928196 1170940301162840065) * 2^24)
private def maskWord66 : Nat := ((appendWord 4612829510520274944 68719476737) * 2^18)
private def maskWord71 : Nat := ((appendWord ((appendWord 72075186225020932 4399120252993) * 2^14) 1152925902653358081) * 2^30)
private def maskWord72 : Nat := ((appendWord ((appendWord (appendWord 1024 274878955780) 4398063292417) * 2^8) 18014398509486081) * 2^12)
private def maskWord73 : Nat := ((appendWord ((appendWord 4363124992 1171217378093039681) * 2^14) 1152921504607109121) * 2^60)
private def maskWord74 : Nat := (appendWord (appendWord (appendWord 17039360 4575067883175952) 4683743891638190340) 1152925971373101057)
private def maskWord100 : Nat := ((appendWord ((appendWord 4611703614908399616 1152925902670135297) * 2^32) 18014399583223809) * 2^12)
private def maskWord103 : Nat := ((appendWord ((appendWord 1048576 68719738881) * 2^26) 1170935903116328961) * 2^36)
private def maskWord116 : Nat := ((appendWord (4398046511105 * 2^62) 18300271532707905) * 2^66)
private def maskWord119 : Nat := ((appendWord ((appendWord 4683743887343222784 1) * 2^8) 1090519041) * 2^30)
private def maskWord124 : Nat := (appendWord ((appendWord (18300271532969985 * 2^20) 1171217378093039617) * 2^32) 16777280)
private def maskWord127 : Nat := (appendWord (appendWord 168837 2813146767672555602) 8116860135341786407)
private def maskWord129 : Nat := (appendWord (appendWord 4025349 2813146767672555602) 8116860136329083608)
private def maskWord130 : Nat := (appendWord (appendWord 114691 9225342421823127608) 31526159493628800)
private def maskWord131 : Nat := (appendWord (appendWord 114691 9225342421823129543) 18415184654047904640)
private def maskWord134 : Nat := ((appendWord (3458870070158131203 * 2^11) 3458870070158131203) * 2^10)
private def maskWord136 : Nat := ((appendWord (appendWord 384 216236553586862078) 3458870070158131203) * 2^10)
private def maskWord138 : Nat := ((appendWord (8070696830368972807 * 2^11) 8070696830368972807) * 2^12)
private def maskWord140 : Nat := ((appendWord (1152675212928712711 * 2^11) 8070696830368972807) * 2^12)
private def maskWord141 : Nat := (appendWord (1152886320234790911 * 2^11) 32767)
private def maskWord142 : Nat := (appendWord (appendWord 17408 9800131865448038408) 9228157257492201608)
private def maskWord143 : Nat := (appendWord (1148101245630709623 * 2^11) 32631)
private def maskWord144 : Nat := (appendWord (appendWord 17535 8575152766869813256) 9228157257492234103)
private def maskWord145 : Nat := ((appendWord 67106816 35183298379775) * 2^15)
private def maskWord146 : Nat := (appendWord (appendWord 526352 1161964164193747201) 144682553390403600)
private def maskWord147 : Nat := ((appendWord 58685440 30768071995375) * 2^15)
private def maskWord148 : Nat := (appendWord (appendWord 526352 1161965811246596353) 1008212598370832400)
private def maskWord149 : Nat := ((appendWord 67106816 35183298379775) * 2^30)
private def maskWord150 : Nat := (appendWord ((appendWord 2048 5764783450263552005) * 2^9) 1441195862565888001)
private def maskWord151 : Nat := ((appendWord 25163776 13193065803775) * 2^31)
private def maskWord152 : Nat := (appendWord (appendWord 1048736 126096941359566335) 16429193011419717633)
private def maskWord153 : Nat := (appendWord 35152262 1756832699114457120)
private def maskWord154 : Nat := (appendWord (appendWord 127 18374686479738732543) 18446708889337495551)
private def maskWord155 : Nat := (appendWord (appendWord 115715 9801820766849482808) 9255179679915312008)
private def maskWord156 : Nat := (appendWord (appendWord 124 8574853690578681799) 9191530180114414711)
private def maskWord157 : Nat := (appendWord (appendWord 115836 8576841668268113863) 9191531150806645879)
private def maskWord158 : Nat := (appendWord (8070696830368972807 * 2^11) 8070696830368972807)
private def maskWord159 : Nat := (appendWord (8070696830368972807 * 2^11) 8070696831442255864)
private def maskWord162 : Nat := (appendWord (appendWord 168197 2452847802031083602) 2352076685078234402)
private def maskWord164 : Nat := (appendWord (appendWord 4025989 2452847802031083602) 2352076685078234402)
private def maskWord173 : Nat := ((appendWord (18018796572770305 * 2^26) 18014399583223809) * 2^42)
private def maskWord174 : Nat := (appendWord ((appendWord 1125899907891460 1170935903116333057) * 2^14) 18295873486192704)
private def maskWord175 : Nat := ((appendWord ((appendWord 4684887383731077120 69793218561) * 2^26) 4398046511105) * 2^18)
private def maskWord176 : Nat := ((appendWord ((appendWord (18014399600005185 * 2^14) 68719738945) * 2^14) 1) * 2^12)
private def maskWord177 : Nat := ((appendWord ((appendWord 72057868916899840 281474976710657) * 2^20) 18014398526259201) * 2^30)
private def maskWord178 : Nat := ((appendWord ((appendWord 4611686018428453120 18295873486454785) * 2^14) 18014398509481985) * 2^24)
private def maskWord180 : Nat := (appendWord (appendWord ((appendWord 1064964 1090785281) * 2^10) 1126174784749828) 1153202979583557633)
private def maskWord192 : Nat := (appendWord (appendWord 15360 8647175175395328007) 9227594290358386808)
private def maskWord193 : Nat := (appendWord (appendWord 15360 8647175175395328007) 9227629215958696056)
private def maskWord218 : Nat := ((appendWord (appendWord 1024 72075461101879300) 18014467246002177) * 2^24)
private def maskWord219 : Nat := (appendWord ((appendWord 68157440 18295942205673473) * 2^8) 281544770191424)
private def maskWord220 : Nat := ((appendWord (appendWord 16 4611686018494513156) 1152925903727362049) * 2^24)
private def maskWord223 : Nat := ((appendWord 72057594037927940 1152921504623624257) * 2^42)
private def maskWord225 : Nat := (appendWord ((appendWord 4 1171221845949812801) * 2^32) 1170935903133372417)
private def maskWord231 : Nat := ((appendWord 274877906944 18014398509486081) * 2^18)
private def maskWord232 : Nat := (appendWord (appendWord 593655728696 11640160861165216134) 1756832767850711072)
private def maskWord239 : Nat := ((appendWord (appendWord 1024 4611703610614480900) 1171221776139812929) * 2^12)
private def maskWord247 : Nat := ((appendWord (68719738945 * 2^38) 68719476737) * 2^24)
private def maskWord248 : Nat := (appendWord (appendWord 593659924024 11712218459498128010) 2927768672041048096)
private def maskWord249 : Nat := (appendWord (appendWord 130051 17872517597218455615) 9259120449852015608)
private def maskWord251 : Nat := ((appendWord 256 1) * 2^84)
private def maskWord252 : Nat := (appendWord (appendWord 593387294264 11711092284645220998) 2909749875468277792)
private def maskWord257 : Nat := ((appendWord (18295873486196737 * 2^14) 1073741825) * 2^24)
private def maskWord263 : Nat := (appendWord (appendWord 593391488552 11711092555228144010) 2927768672041048096)
private def maskWord268 : Nat := ((appendWord 1125899906842624 1152921504606846977) * 2^48)
private def maskWord273 : Nat := (appendWord (appendWord 524047 18311633611113105663) 17149746962237550593)
private def maskWord287 : Nat := ((appendWord (18018796572770305 * 2^20) 285873023221825) * 2^12)


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

section Live

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)

def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)

def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'

variable {bop uop goal}

theorem build_mono {k n : ℕ} {av : Finset α} (h : build bop uop goal k av) (hle : k ≤ n) :
    build bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem build_subset {k : ℕ} {av1 av2 : Finset α} (h : build bop uop goal k av1) (hsub : av1 ⊆ av2) :
    build bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAv_subset_right {u : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAv bop uop u av0 av1) (hsub : av2 ⊆ av1) : reachAv bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_build {u m : ℕ} {av0 av : Finset α}
    (hr : reachAv bop uop u av0 av) (hb : build bop uop goal m av) :
    build bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using build_subset hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem reachAv_snoc_noop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av) :
    reachAv bop uop (u + 1) av0 av := Or.inl h

theorem reachAv_snoc_bop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem reachAv_snoc_uop {u : ℕ} {av0 av : Finset α} (h : reachAv bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAv bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)

theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAv bop uop u av0 s) (hs : liveStep bop uop s z s') :
    reachAv bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact reachAv_subset_right (reachAv_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)

theorem compress_trace {k : ℕ} {av : Finset α} (h : build bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, liveTrace bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    build bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, build_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, build_subset hb hsub⟩)

theorem liveTrace_card {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega

theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩

theorem liveTrace_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : liveTrace bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega

end Live

section Por

variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)

def liveStepPor (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOk bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def livePor : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', liveStepPor bop uop ls s z s' ∧ livePor z zs s'

variable {bop uop goal}

theorem livePor_to_trace {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : livePor bop uop goal ls zs s) :
    liveTrace bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : liveStep bop uop s0 z1 s1) (h2 : liveStep bop uop s1 z2 s2)
    (hnot : ¬ liveStepPor bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStep bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStep bop uop s0 z2 sm ∧ liveStep bop uop sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'

def traceReach (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, liveStep bop uop s0 z sm ∧ traceReach bop uop zs sm s

lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : traceReach bop uop q s1 s2) :
    traceReach bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveStep bop uop s1 z s2) :
    traceReach bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩

lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReach bop uop p s0 s1) (h2 : liveTrace bop uop goal q s1) :
    liveTrace bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩

lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReach bop uop p s0 s) :
    reachAv bop uop p.length av0 s := by
  have h0 : reachAv bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      reachAv bop uop u av0 s1 → traceReach bop uop p s1 s2 → reachAv bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h

lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, liveTrace bop uop goal ys s') → ¬ listLex ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      traceReach bop uop pfx s0 s →
      liveTrace bop uop goal sfx s →
      livePor bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPor bop uop (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, traceReach bop uop prev_rev.reverse s0 s_prev ∧ liveStep bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReach bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, traceReach bop uop L s_cur s_prev ∧ liveStep bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold traceReach at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold traceReach at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, liveStep bop uop s_cur u sm ∧ traceReach bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAv bop uop prev_rev.reverse.length av0 s' :=
            reachAv_subset_right (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTrace bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : build bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : build bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            reachAv_build hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_trace hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : liveTrace bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReach bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩

theorem exists_min_por {k : ℕ} {av0 : Finset ℕ} (h : build bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, livePor bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_trace h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, liveTrace bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ liveTrace bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTrace bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor

end Por

section Lists

theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl

theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl

theorem all_map_eq {α β : Type} (L : List α) (g : α → β) (f : β → Bool)
    (h : (L.map g).all f = true) : L.all (fun x => f (g x)) = true := by
  simpa [List.all_map] using h

theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h

theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)

theorem singleton_list_map {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc

lemma split_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩

end Lists

section BitPacked

lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl

theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl

def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63

lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]

lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp

lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)

lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl

lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)

def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L

def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest

lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih =>
    unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega

lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)

lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩

lemma packedBInit_props (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)

lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx

lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide

lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide

lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide

lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy

end BitPacked

section MaskOps

def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av

lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]

lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl

lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp

lemma land_self_of_sub {M x : ℕ} (h : x &&& M = x) : x &&& M = x := h
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp

lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩

lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩

def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')

lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp

theorem liveTrace_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTrace (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        build (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩

end MaskOps

section Encoding

def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l

theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega

def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)

lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]

lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]

lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]

lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp

lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp

lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]

def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)

lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩

end Encoding

structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq

structure St where
  ls : ℕ
  pz : ℕ
  ws : List W
  deriving DecidableEq

section FastEval

def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n

def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl

def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl

def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)

theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all

def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d

def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws

theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl

theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]

theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]

def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws

def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)

def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws

theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp

def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)

theorem isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]

def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc

theorem revK_eq (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp

def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws

theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [isGoalW]; rfl
    | cons _ _ => simp [isGoalW]

def reach1W (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws

def reach2W (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws

def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws

theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]

def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (ncuts false c) m60))
    chkT

def bOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))

def bOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (bOneG m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (bOneL cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (porOk ls a.tt b.tt tt)

def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut

def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut

def uOneG (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))

def uOneL (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (uOneG m60 guard d maxNext sz next a preCut pre post tt pz0)
        (isFreshW cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)

def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (uOneL cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (porOk1 ls a.tt tt)

def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut

def stepF (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (bOuter cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))

def KWSpanSpec (step source packed n : ℕ) : Prop :=
  ∀ r, packed.testBit r = true ↔ ∃ j < n, source.testBit (r + j * step) = true

def kwSpanLinear (s x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => kwSpanLinear s x n ||| (x >>> (n*s))

def kwSpanCore (s x : ℕ) : ℕ → ℕ → ℕ
  | 0, n => kwSpanLinear s x n
  | f+1, n =>
    if n ≤ 1 then kwSpanLinear s x n else
    let h := n/2
    let a := kwSpanCore s x f h
    let b := a ||| (a >>> (h*s))
    if n%2 = 0 then b else b ||| (x >>> ((h+h)*s))

def kwSpan (step n x : ℕ) : ℕ := kwSpanCore step x 5 n

def kwRowStarts (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => kwRowStarts d n ||| 2 ^ (n*d)

def kwRowBits (rowStarts d x : ℕ) : ℕ := rowStarts &&& kwSpan 1 d x

def kwColBits (n d x : ℕ) : ℕ := (2^d-1) &&& kwSpan d n x

def kwPairs (ps ns : List ℕ) := ps.flatMap fun p => ns.map (fun q => (p,q))

def kwCovers : List W → ℕ × ℕ
  | [] => (0,0)
  | w :: ws =>
    let p := kwCovers ws
    (w.s0 ||| p.1, p.2 ||| (w.s0 &&& p.1))

def kwPrivate (dup : ℕ) (w : W) := w.s0 ^^^ (w.s0 &&& dup)

def kwPackedRect (n d rows dup : ℕ) (v : W) : ℕ × ℕ × ℕ :=
  let x := kwPrivate dup v
  (v.tt, kwRowBits rows d x, kwColBits n d x)

def kwPackedOK : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (a,r,c) :: xs =>
    xs.all (fun z => a == z.1 || (r &&& z.2.1 == 0) || (c &&& z.2.2 == 0)) && kwPackedOK xs

def kwPacked (n d rows : ℕ) (ws : List W) : Bool :=
  let dup := (kwCovers ws).2
  kwPackedOK (ws.map (kwPackedRect n d rows dup))

def kwPos (M t : ℕ) (cells : List ℕ) := cells.filter fun b => M.testBit b && t.testBit b

def kwNeg (M t : ℕ) (cells : List ℕ) := cells.filter fun b => M.testBit b && !t.testBit b

def kwGuard (cell target k : ℕ) (ws : List W) : Bool :=
  if Nat.beq (lenW ws) (k+1) then
    let n := (kwPos cell target (List.range 25)).length
    let d := (kwNeg cell target (List.range 25)).length
    kwPacked n d (kwRowStarts d n) ws
  else true

lemma kwNoReach (c w : Bool) (h : !w = true) : !(c && w) = true := by
  cases c <;> simp_all

def noptF (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => reach1W target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => reach2W cell target ngoal ws)
            (fun k2 _ ls pz ws => kwGuard cell target (k2+3) ws && stepF cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws)
            k1)
        k)

def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)

def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]

theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls pz c = (keepChk m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (ncuts false c) m60 <;> cases disjPair m60 c <;> simp

def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then keepChk m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])

def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)

def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)

def kidsUOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])

def kidsU (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))

def kidsL (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    kidsU cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0

lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp

theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne bOneL bOneG kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]

theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne uOneL uOneG kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, Bool.and_assoc]

theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (kidsU cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp

theorem stepF_eq (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    stepF cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (ncuts false st0.ws) m60 <;> simp

theorem expand_refute (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL cell m60 guard (k + 2))).all
      (fun s => !noptF cell target ngoal m60 guard (k + 2) s.ls s.pz s.ws) = true) :
    L.all (fun s => !noptF cell target ngoal m60 guard (k + 3) s.ls s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !(kwGuard cell target (k+3) s.ws && stepF cell target m60 guard (k + 2) (noptF cell target ngoal m60 guard (k + 2)) s.ls s.pz s.ws) = true
  apply kwNoReach
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL cell m60 guard (k + 2) s).any (fun c => noptF cell target ngoal m60 guard (k + 2) c.ls c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this

def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws

def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)

end FastEval

section Soundness

def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)

structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b

lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)

lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl

lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]

lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]

lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]

lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4

lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp

lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp

lemma ncuts1_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr

lemma ncuts0_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := liveTrace_card h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr

theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), liveTrace (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := liveTrace_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTrace_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩

lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]

lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1

lemma disjPair_of_live {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_live hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)

lemma reach1W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]

lemma reach2W_complete {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTrace_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega

def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum

lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht

def LaneInv (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      reachAv (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k

lemma laneInv_guard {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes k pz ws)
    (htr : liveTrace (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTrace_proj_submat hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := reachAv_build hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (build_mono hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega

lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (ncuts d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc

lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq

lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (bit01_and h1 h2).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega

lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInv avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInv avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        reachAv (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, reachAv_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, reachAv_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega

lemma step_kidsL {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInv avM_fn lanes (k + 3) pz ws)
    (hpor : livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
        livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := livePor_to_trace hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := livePor_to_trace htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := liveTrace_card htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInv_guard hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold keepChk; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := disjPair_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInv avM_fn lanes (k + 2) c.pz c.ws ∧
              livePor (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInv avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (WWF_c_bitLane hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, land_eq, lor_eq, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold kidsL; simp only [lenW_eq]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact ncuts0_of_live hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := ncuts0_of_live hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => ncuts1_of_live hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInv_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_live hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, cpz, cws⟩ ∈ kidsUOne M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ kidsU M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩

structure KWLabel (target : ℕ) (s : Finset ℕ) where
  own : ℕ → ℕ → ℕ
  mem : ∀ i j, own i j ∈ s
  rect : ∀ i j i' j', own i j = own i' j' → own i j' = own i j
  separates : ∀ i j, target.testBit i = true → target.testBit j = false →
    (own i j).testBit i = true ∧ (own i j).testBit j = false

def kwChoice (z a b x : ℕ) (p : Bool) : ℕ := if x = z then (if p then a else b) else x

lemma kwChoice_inj {rest : Finset ℕ} {a b z x y : ℕ} (p q : Bool) (hab : a ≠ b)
    (ha : a ∉ rest) (hb : b ∉ rest) (hz : z ∉ rest)
    (hx : x = z ∨ x ∈ rest) (hy : y = z ∨ y ∈ rest)
    (e : kwChoice z a b x p = kwChoice z a b y q) : x = y ∧ (x = z → p = q) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · cases p <;> cases q <;> simp_all [kwChoice, hx, hy]
  · have hyz : y ≠ z := fun h => hz (h ▸ hy)
    have he : (if p then a else b) = y := by simpa [kwChoice, hx, hyz] using e
    exfalso
    cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] at he <;> subst y <;> contradiction
  · have hxz : x ≠ z := fun h => hz (h ▸ hx)
    have he : x = (if q then a else b) := by simpa [kwChoice, hxz, hy] using e
    exfalso
    cases q <;> simp only [Bool.false_eq_true, ↓reduceIte] at he <;> subst x <;> contradiction
  · have hxz : x ≠ z := fun h => hz (h ▸ hx)
    have hyz : y ≠ z := fun h => hz (h ▸ hy)
    simpa [kwChoice, hxz, hyz] using e

def kw_refine {target a b z : ℕ} {rest : Finset ℕ}
    (hab : a ≠ b) (ha : a ∉ rest) (hb : b ∉ rest) (hz : z ∉ rest)
    (L : KWLabel target (insert z rest)) (choose : ℕ → ℕ → Bool)
    (hchoose : ∀ i j i' j', choose i j = choose i' j' → choose i j' = choose i j)
    (hsep : ∀ i j, z.testBit i = true → z.testBit j = false →
      (if choose i j then a else b).testBit i = true ∧ (if choose i j then a else b).testBit j = false) :
    KWLabel target (insert a (insert b rest)) where
  own i j := kwChoice z a b (L.own i j) (choose i j)
  mem i j := by
    rcases Finset.mem_insert.mp (L.mem i j) with he | hr
    · cases h : choose i j <;> simp [kwChoice, he, h]
    · have hne : L.own i j ≠ z := fun e => hz (e ▸ hr)
      simp [kwChoice, hne, hr]
  rect i j i' j' e := by
    have h := kwChoice_inj (choose i j) (choose i' j') hab ha hb hz
      (Finset.mem_insert.mp (L.mem i j)) (Finset.mem_insert.mp (L.mem i' j')) e
    have hc := L.rect i j i' j' h.1
    by_cases hz' : L.own i j = z
    · simp [kwChoice, hc, hz', hchoose i j i' j' (h.2 hz')]
    · simp [kwChoice, hc, hz']
  separates i j hp hn := by
    have h := L.separates i j hp hn
    by_cases he : L.own i j = z
    · rw [he] at h
      simpa [kwChoice, he] using hsep i j h.1 h.2
    · simpa [kwChoice, he] using h

def kw_and {target a b : ℕ} {rest : Finset ℕ} (hab : a ≠ b) (ha : a ∉ rest) (hb : b ∉ rest)
    (hz : a &&& b ∉ rest) (L : KWLabel target (insert (a &&& b) rest)) :
    KWLabel target (insert a (insert b rest)) :=
  kw_refine hab ha hb hz L (fun _ j => !a.testBit j) (fun _ _ _ _ h => h.symm) (by
    intro i j hp hn
    simp only [Nat.testBit_land, Bool.and_eq_true] at hp
    cases e : a.testBit j <;> simp_all [Nat.testBit_land])

def kw_or {target a b : ℕ} {rest : Finset ℕ} (hab : a ≠ b) (ha : a ∉ rest) (hb : b ∉ rest)
    (hz : a ||| b ∉ rest) (L : KWLabel target (insert (a ||| b) rest)) :
    KWLabel target (insert a (insert b rest)) :=
  kw_refine hab ha hb hz L (fun i _ => a.testBit i) (fun _ _ _ _ _ => rfl) (by
    intro i j hp hn
    simp only [Nat.testBit_lor, Bool.or_eq_false_iff] at hn
    cases e : a.testBit i <;> simp_all [Nat.testBit_lor])

theorem kw_of_tight {M target : ℕ} {zs : List ℕ} {s : Finset ℕ}
    (h : liveTrace (bopM M) (uopM M) target zs s) (hsize : s.card = zs.length+1) :
    Nonempty (KWLabel target s) := by
  induction zs generalizing s with
  | nil =>
    change s = {target} at h
    subst s
    exact ⟨⟨fun _ _ => target, fun _ _ => Finset.mem_singleton_self _,
      fun _ _ _ _ _ => rfl, fun _ _ hp hn => ⟨hp, hn⟩⟩⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hz : z ∉ rest := fun h => hout (Finset.mem_union_right A h)
    have hc := liveTrace_card htl
    rw [Finset.card_insert_of_notMem hz] at hc
    simp only [List.length_cons] at hsize
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a,b,hab,rfl,hzop⟩ | ⟨a,rfl,_⟩
    · rw [Finset.card_pair hab] at hu
      have hs : (insert z rest).card = zs.length + 1 := by rw [Finset.card_insert_of_notMem hz]; omega
      have hsum : ({a,b} ∪ rest).card = 2 + rest.card := by omega
      have hunion : ({a,b} ∪ rest) = insert a (insert b rest) := by ext x; simp [or_assoc]
      rw [hunion] at hsum ⊢
      have hb : b ∉ rest := by
        intro hh; rw [Finset.insert_eq_of_mem hh] at hsum
        have := Finset.card_insert_le a rest; omega
      have ha : a ∉ rest := by
        intro hh; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hh), Finset.card_insert_of_notMem hb] at hsum
        omega
      obtain ⟨L⟩ := ih htl hs
      rcases (Finset.mem_filter.mp hzop).1 |> Finset.mem_insert.mp with hz1 | hz2
      · subst z; exact ⟨kw_and hab ha hb hz L⟩
      · have he := Finset.mem_singleton.mp hz2
        subst z; exact ⟨kw_or hab ha hb hz L⟩
    · rw [Finset.card_singleton] at hu
      omega

theorem kwSpanZero (step source : ℕ) : KWSpanSpec step source 0 0 := by
  intro r
  simp

theorem kwSpanOne (step source : ℕ) : KWSpanSpec step source source 1 := by
  intro r
  simp

theorem kwSpanMerge {step src a b n m : ℕ}
    (ha : KWSpanSpec step src a n) (hb : KWSpanSpec step src b m) :
    KWSpanSpec step src (a ||| (b >>> (n * step))) (n + m) := by
  intro r
  rw [Nat.testBit_lor, Nat.testBit_shiftRight, Bool.or_eq_true, ha r, hb (n*step+r)]
  constructor
  · rintro (⟨j, hj, h⟩ | ⟨j, hj, h⟩)
    · exact ⟨j, by omega, h⟩
    · refine ⟨n+j, by omega, ?_⟩
      simpa only [Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
  · rintro ⟨j, hj, h⟩
    by_cases hlt : j < n
    · exact Or.inl ⟨j, hlt, h⟩
    · right
      refine ⟨j-n, by omega, ?_⟩
      have he : n + (j-n) = j := by omega
      have hw : r + j*step = n*step+r+(j-n)*step := by
        conv_lhs => rw [← he, Nat.add_mul]
        ac_rfl
      rwa [← hw]

theorem kwSpanLinear_spec (s x n : ℕ) : KWSpanSpec s x (kwSpanLinear s x n) n := by
  induction n with
  | zero => exact kwSpanZero _ _
  | succ n ih => exact kwSpanMerge ih (kwSpanOne _ _)

theorem kwSpanCore_spec (s x f n : ℕ) : KWSpanSpec s x (kwSpanCore s x f n) n := by
  induction f generalizing n with
  | zero => exact kwSpanLinear_spec _ _ _
  | succ f ih =>
    simp only [kwSpanCore]
    split
    · exact kwSpanLinear_spec _ _ _
    · have h := kwSpanMerge (ih (n/2)) (ih (n/2))
      split
      · rename_i hn
        have hn' : n/2+n/2 = n := by omega
        rwa [hn'] at h
      · rename_i hn
        have hn' : n/2+n/2+1 = n := by omega
        have hh := kwSpanMerge h (kwSpanOne s x)
        rwa [hn'] at hh

theorem kwSpan_testBit (step n x r : ℕ) :
    (kwSpan step n x).testBit r = true ↔ ∃ j < n, x.testBit (r+j*step) = true :=
  kwSpanCore_spec step x 5 n r

theorem kwRowStarts_bit (d n r : ℕ) :
    (kwRowStarts d n).testBit r = true ↔ ∃ i < n, r=i*d := by
  induction n with
  | zero => simp [kwRowStarts]
  | succ n ih =>
    rw [kwRowStarts, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro (⟨i, hi, h⟩ | he)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, he.symm⟩
    · rintro ⟨i, hi, h⟩
      by_cases hl : i < n
      · exact Or.inl ⟨i, hl, h⟩
      · have : i = n := by omega
        subst i
        exact Or.inr h.symm

theorem kwRows_overlap {n d x y : ℕ}
    (h : kwRowBits (kwRowStarts d n) d x &&& kwRowBits (kwRowStarts d n) d y ≠ 0) :
    ∃ i < n, (∃ j < d, x.testBit (i*d+j) = true) ∧ (∃ j < d, y.testBit (i*d+j) = true) := by
  obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
  simp only [kwRowBits, Nat.testBit_land, Bool.and_eq_true, kwRowStarts_bit, kwSpan_testBit, Nat.mul_one] at hr
  obtain ⟨⟨⟨i,hi,he⟩, hx⟩, _, hy⟩ := hr
  subst r
  exact ⟨i,hi,hx,hy⟩

theorem kwCols_overlap {n d x y : ℕ}
    (h : kwColBits n d x &&& kwColBits n d y ≠ 0) :
    ∃ j < d, (∃ i < n, x.testBit (i*d+j) = true) ∧ (∃ i < n, y.testBit (i*d+j) = true) := by
  obtain ⟨r, hr⟩ := Nat.exists_testBit_of_ne_zero h
  simp only [kwColBits, Nat.testBit_land, Bool.and_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq, kwSpan_testBit] at hr
  obtain ⟨⟨hi, hx⟩, _, hy⟩ := hr
  exact ⟨r,hi, by simpa only [Nat.add_comm r] using hx, by simpa only [Nat.add_comm r] using hy⟩

theorem kwPairs_length (ps ns : List ℕ) : (kwPairs ps ns).length = ps.length * ns.length := by
  induction ps with
  | nil => simp [kwPairs]
  | cons p ps ih => change (ns.map _ ++ kwPairs ps ns).length = _
                    simp only [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem kwPairs_index_lt {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
    i * ns.length + j < (kwPairs ps ns).length := by
  rw [kwPairs_length]
  calc
    _ < i * ns.length + ns.length := Nat.add_lt_add_left hj _
    _ = (i+1) * ns.length := (Nat.succ_mul _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hi

theorem kwPairs_get {ps ns : List ℕ} {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length) :
    (kwPairs ps ns)[i * ns.length + j]'(kwPairs_index_lt hi hj) = (ps[i],ns[j]) := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero =>
      simp only [kwPairs, List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
    | succ i =>
      have h' : i < ps.length := by simpa using hi
      have hh := ih h'
      simp only [kwPairs, List.flatMap_cons, Nat.succ_mul, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp; omega)]
      simpa only [kwPairs,List.length_map,show i * ns.length + ns.length + j - ns.length = i * ns.length + j by omega] using hh

theorem kwCovers_any {ws : List W} {w : W} {r : ℕ} (hw : w ∈ ws) (hr : w.s0.testBit r = true) :
    (kwCovers ws).1.testBit r = true := by
  induction ws with
  | nil => simp at hw
  | cons a ws ih =>
    simp only [kwCovers, Nat.testBit_lor, Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl hr
    · exact Or.inr (ih hw)

theorem kwCovers_twice {ws : List W} {u w : W} {r : ℕ}
    (hu : u ∈ ws) (hw : w ∈ ws) (huw : u.tt ≠ w.tt)
    (qu : u.s0.testBit r = true) (qw : w.s0.testBit r = true) :
    (kwCovers ws).2.testBit r = true := by
  induction ws with
  | nil => simp at hu
  | cons a ws ih =>
    simp only [kwCovers, Nat.testBit_lor, Nat.testBit_land, Bool.or_eq_true, Bool.and_eq_true]
    rcases List.mem_cons.mp hu with huu | hut
    · subst a
      rcases List.mem_cons.mp hw with hww | hwt
      · exact (huw (congrArg W.tt hww.symm)).elim
      · exact Or.inr ⟨qu, kwCovers_any hwt qw⟩
    · rcases List.mem_cons.mp hw with hww | hwt
      · subst a; exact Or.inr ⟨qw, kwCovers_any hut qu⟩
      · exact Or.inl (ih hut hwt)

theorem kwPrivate_owner {M t : ℕ} {ps ns : List ℕ} {lanes : List (ℕ × ℕ)}
    {ws : List W} {w : W} (l : KWLabel t (ws.map W.tt).toFinset)
    (hf : ∀ v ∈ ws, WWF M (kwPairs ps ns) lanes v) (hw : w ∈ ws)
    (hp : ∀ p ∈ ps, t.testBit p = true) (hn : ∀ n ∈ ns, t.testBit n = false)
    {i j : ℕ} (hi : i < ps.length) (hj : j < ns.length)
    (h : (kwPrivate (kwCovers ws).2 w).testBit (i*ns.length+j) = true) :
    l.own ps[i] ns[j] = w.tt := by
  let r := i*ns.length+j
  have hs : w.s0.testBit r = true ∧ (kwCovers ws).2.testBit r = false := by
    change (kwPrivate (kwCovers ws).2 w).testBit r = true at h
    simpa [kwPrivate, Nat.testBit_xor, Nat.testBit_land] using h
  by_contra hne
  obtain ⟨v,hv,he⟩ := List.mem_map.mp (List.mem_toFinset.mp (l.mem ps[i] ns[j]))
  obtain ⟨hvp,hvn⟩ := l.separates ps[i] ns[j] (hp _ (List.getElem_mem hi)) (hn _ (List.getElem_mem hj))
  have vv : v.s0.testBit r = true := by
    change v.s0.testBit (i*ns.length+j) = true
    rw [WWF_testBit_s0 (hf v hv), dite_eq_left (kwPairs_index_lt hi hj), kwPairs_get hi hj, he]
    simp [hvp,hvn]
  have hbad := kwCovers_twice hv hw (he ▸ hne) vv hs.1
  simp [hs.2] at hbad

theorem kwPacked_sound {M t : ℕ} {ps ns : List ℕ} {lanes : List (ℕ × ℕ)}
    {ws : List W} (l : KWLabel t (ws.map W.tt).toFinset)
    (hf : ∀ v ∈ ws, WWF M (kwPairs ps ns) lanes v)
    (hp : ∀ p ∈ ps, t.testBit p = true) (hn : ∀ n ∈ ns, t.testBit n = false) :
    kwPacked ps.length ns.length (kwRowStarts ns.length ps.length) ws = true := by
  let d := ns.length; let n := ps.length; let rows := kwRowStarts d n
  let dup := (kwCovers ws).2
  change kwPackedOK (ws.map (kwPackedRect n d rows dup)) = true
  suffices hh : ∀ vs : List W, (∀ v ∈ vs, v ∈ ws) →
      kwPackedOK (vs.map (kwPackedRect n d rows dup)) = true from hh _ (fun _ h => h)
  intro vs
  induction vs with
  | nil => intro _; rfl
  | cons a vs ih =>
    intro hvs
    have ha := hvs _ List.mem_cons_self
    have htail : ∀ v ∈ vs, v ∈ ws := fun _ h => hvs _ (List.mem_cons_of_mem _ h)
    change (_ && kwPackedOK (vs.map (kwPackedRect n d rows dup))) = true
    rw [Bool.and_eq_true]
    refine ⟨List.all_eq_true.mpr ?_, ih htail⟩
    intro el hel
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hel
    have hb' := htail _ hb
    change ((a.tt == b.tt || kwRowBits rows d (kwPrivate dup a) &&& kwRowBits rows d (kwPrivate dup b) == 0) ||
       kwColBits n d (kwPrivate dup a) &&& kwColBits n d (kwPrivate dup b) == 0) = true
    simp only [Bool.or_eq_true,beq_iff_eq]
    by_contra hbad
    push Not at hbad
    obtain ⟨⟨hne,hr⟩,hc⟩ := hbad
    obtain ⟨i,hi,⟨ja,hja,ba1⟩,⟨jb,hjb,bb1⟩⟩ := kwRows_overlap hr
    obtain ⟨j,hj,⟨ia,hia,ba2⟩,⟨ib,hib,bb2⟩⟩ := kwCols_overlap hc
    have own {v : W} (hv : v ∈ ws) {i j : ℕ} (hi : i < n) (hj : j < d)
        (hpv : (kwPrivate dup v).testBit (i*d+j) = true) :
        l.own ps[i] ns[j] = v.tt := kwPrivate_owner l hf hv hp hn hi hj hpv
    have ma := own ha hi hja ba1
    have mb := own hb' hi hjb bb1
    have na := own ha hia hj ba2
    have nb := own hb' hib hj bb2
    have la := (l.rect _ _ _ _ (ma.trans na.symm)).trans ma
    have lb := (l.rect _ _ _ _ (mb.trans nb.symm)).trans mb
    exact hne (la.symm.trans lb)

theorem kwPacked_mkPairs {M t : ℕ} {cells : List ℕ} {lanes : List (ℕ × ℕ)} {ws : List W}
    (l : KWLabel t (ws.map W.tt).toFinset)
    (hf : ∀ v ∈ ws, WWF M (mkPairs M t cells) lanes v) :
    kwPacked (kwPos M t cells).length (kwNeg M t cells).length
      (kwRowStarts (kwNeg M t cells).length (kwPos M t cells).length) ws = true := by
  apply kwPacked_sound (M := M) (ps := kwPos M t cells) (ns := kwNeg M t cells) l hf
  · intro p h; exact (by simpa only [kwPos, List.mem_filter, Bool.and_eq_true] using h : p ∈ cells ∧ M.testBit p = true ∧ t.testBit p = true).2.2
  · intro n h; exact (by simpa only [kwNeg, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] using h : n ∈ cells ∧ M.testBit n = true ∧ t.testBit n = false).2.2

theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hpLayout : pairs = mkPairs M target (List.range 25))
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePor (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact reach1W_complete hnd (livePor_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (livePor_to_trace hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change (kwGuard M target (k + 3) ws && stepF M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls pz ws) = true
        rw [Bool.and_eq_true]
        constructor
        · unfold kwGuard
          split_ifs with hsz
          · have hc := liveTrace_card (livePor_to_trace hpor)
            have hcard : (ws.map W.tt).toFinset.card = ws.length := by rw [List.toFinset_card_of_nodup hnd, List.length_map]
            rw [hcard] at hc
            rw [lenW_eq, Nat.beq_eq] at hsz
            obtain ⟨hl⟩ := kw_of_tight (livePor_to_trace hpor) (by omega)
            exact kwPacked_mkPairs hl (hpLayout ▸ hwf)
          · rfl
        · have hst := stepF_eq M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
            (noptF M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
          rw [hst, Bool.or_eq_true]
          by_cases hg : ws.map W.tt = [target]
          · left; simp [isGoalW_eq, hg]
          · right; rw [List.any_eq_true]
            obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := step_kidsL hp hL_ok hnd hwf hinv hpor hle hg
            exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩

def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest

def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest

lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)

lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩

end Soundness

section CircP

def NM : ℕ := 25
def CELL_FULL : ℕ := 33554431
def TARGET_FULL : ℕ := 9672835

lemma hCELL_def : CELL_FULL = 2 ^ NM - 1 := by decide +kernel

lemma testBit_CELL (r : ℕ) : CELL_FULL.testBit r = decide (r < NM) := by
  rw [hCELL_def, Nat.testBit_two_pow_sub_one]

def allCells : List (Fin 5 × Fin 5) := [(0,0),(0,1),(0,2),(0,3),(0,4),(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1),(3,2),(3,3),(3,4),(4,0),(4,1),(4,2),(4,3),(4,4)]
def oneRow (p : Fin 5 × Fin 5) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def X_FULL : List (List Bool) := allCells.map oneRow
def INP_ALL : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]

def avM (M : ℕ) : Finset ℕ := (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefute (M k : ℕ) : Prop := ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avM M)

def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)

def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩

def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)

def mkInpw (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNode (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)

lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)

theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp

theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]

theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]

theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]

theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]

theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl

theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl

lemma land_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

lemma lor_CELL {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, testBit_CELL]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)

def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem beh_new {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl

theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by rw [testBit_CELL]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by rw [testBit_CELL]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h

def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W

theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl

theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      build (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)

lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 10 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 10).all (fun i =>
    let x := beh X_FULL i
    Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (9672835 : ℕ).testBit (5 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel

def swapGateWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))

theorem swapGateWord_bit (i j w k : Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [swapGateWord]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]

def permGateWord : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)

def permGateIndex : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)

theorem permGateWord_bit (xs : List (Nat × Nat)) (w k : Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)

theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (permGateWord xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z : Nat => z.testBit j) eq

theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]

theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]

theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]

theorem permGateWord_zero (xs : List (Nat × Nat)) : permGateWord xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]

theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    build (bopM m) (uopM m) g k s →
    build (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next

def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefuteFrom (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ build (bopM M) (uopM M) (TARGET_FULL &&& M) k (avMA M A)

def maskList : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: maskList xs (am / 2) else maskList xs (am / 2)

def inpA (am : ℕ) : List ℕ := maskList INP_ALL am

theorem subRefuteFrom_all {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M INP_ALL k := h

theorem subRefute_of_all {M k : ℕ} (h : SubRefuteFrom M INP_ALL k) : SubRefute M k := h

theorem avMA_mono {M : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A') : avMA M A ⊆ avMA M A' := by
  intro x hx
  simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx ⊢
  obtain ⟨⟨a, ha, rfl⟩, h0, h1⟩ := hx
  exact ⟨⟨a, h a ha, rfl⟩, h0, h1⟩

theorem subRefuteFrom_mono' {M k : ℕ} {A A' : List ℕ} (h : ∀ a ∈ A, a ∈ A')
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  fun hb => h' (build_subset hb (avMA_mono h))

theorem subRefuteFrom_mono {M k : ℕ} {A A' : List ℕ} (h : A.all (fun a => A'.contains a) = true)
    (h' : SubRefuteFrom M A' k) : SubRefuteFrom M A k :=
  subRefuteFrom_mono' (fun a ha => List.contains_iff_mem.mp (List.all_eq_true.mp h a ha)) h'

theorem maskList_sub (L : List ℕ) : ∀ (am a : ℕ), a ∈ maskList L am → a ∈ L := by
  induction L with
  | nil => intro am a ha; simp [maskList] at ha
  | cons x xs ih =>
    intro am a ha
    simp only [maskList] at ha
    split_ifs at ha
    · rcases List.mem_cons.mp ha with rfl | h'
      · exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih _ _ h'))
    · exact List.mem_cons.mpr (Or.inr (ih _ _ ha))

theorem subRefuteFrom_of_full (am : ℕ) {M k : ℕ} (h : SubRefute M k) : SubRefuteFrom M (inpA am) k :=
  subRefuteFrom_mono' (fun a ha => maskList_sub INP_ALL am a ha) h

theorem ball_full (am : ℕ) {lanes : List (ℕ × ℕ)} (h : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1)) :
    ∀ p ∈ lanes, SubRefuteFrom p.1 (inpA am) (p.2 - 1) :=
  fun p hp => subRefuteFrom_of_full am (h p hp)

def RootFree (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ livePor (bopM M) (uopM M) (TARGET_FULL &&& M) 0 zs S

theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : RootFree M A K []) :
    SubRefuteFrom M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := exists_min_por hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor

theorem rootFree_split (w : ℕ) {M K : ℕ} {A A' req : List ℕ}
    (hA : A.all (fun a => a == w || A'.contains a) = true)
    (h1 : RootFree M A' K req) (h2 : RootFree M A K (w :: req)) : RootFree M A K req := by
  intro zs S hle hS hreq hpor
  by_cases hw : w &&& M ∈ S
  · refine h2 zs S hle hS ?_ hpor
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact hw
    · exact hreq r hr'
  · refine h1 zs S hle ?_ hreq hpor
    intro x hx
    have hxA := hS hx
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hxA ⊢
    obtain ⟨⟨a, ha, rfl⟩, h0, h1'⟩ := hxA
    refine ⟨⟨a, ?_, rfl⟩, h0, h1'⟩
    have hb := List.all_eq_true.mp hA a ha
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at hb
    rcases hb with rfl | hmem
    · exact absurd hx hw
    · exact hmem

def reqIn (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))

def mkInpwA (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNodeA (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)

theorem prove_rootFree {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req := by
  unfold checkNodeA at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 17 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePor (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePor_to_trace hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTrace_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInv (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact laneInv_guard (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_live hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_live hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_live hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_live hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : reqIn M req l = true := by
    simp only [reqIn, List.all_eq_true, land_eq, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs rfl hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2

theorem filter_reqIn_nil (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => reqIn M [] l && p l) = L.filter p := by
  have h : (fun l => reqIn M [] l && p l) = p := by
    funext l; simp [reqIn]
  rw [h]

theorem prove_submatA {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : checkNodeA M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K := by
  refine subRefuteFrom_of_rootFree (prove_rootFree (req := []) hchk hL ?_)
  rw [filter_reqIn_nil]; exact hRoots

theorem transportA (xs : List (ℕ × ℕ)) {M M' k : ℕ} {A A' : List ℕ}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMA M A).image (permGateWord xs) = avMA M' A')
    (h : SubRefuteFrom M' A' k) : SubRefuteFrom M A k := by
  intro hb
  have hb' := permGateWord_build xs M (TARGET_FULL &&& M) k (avMA M A) hb
  rw [hM, hT, hA] at hb'
  exact h hb'

theorem prove_submat {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) hchk hL hRoots

def checkNodeS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 14 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (17 + K))

theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    checkNodeA M target ngoal m60 guard binit K lanes inpw A =
      (checkNodeS M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (checkW M (mkPairs M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl

theorem dedupNat_mem : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ dedupNat xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [dedupNat]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [dedupNat, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [dedupNat, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto

theorem dedupNat_nodup : ∀ (xs acc : List ℕ), acc.Nodup → (dedupNat xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [dedupNat]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [dedupNat, if_pos hc]; exact ih acc h
    · rw [dedupNat, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)

theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl

theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]

theorem mkInpwA_tt (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (mkInpwA M target lanes A).map W.tt =
      dedupNat ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _

theorem checkW_mkW {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    checkW M pairs lanes (mkW pairs lanes y) = true := by
  have e : checkW M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (packFlatA y lanes) (packFlatA y lanes) && Nat.beq (packFlatB y lanes) (packFlatB y lanes) &&
      Nat.beq (Nat.lor (packFlatA y lanes) (packFlatB y lanes))
        (Nat.lor (packFlatA y lanes) (packFlatB y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]

theorem mem_mkInpwA {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ mkInpwA M target lanes A) :
    ∃ x ∈ A, w = mkW (mkPairs M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [mkInpwA, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (dedupNat_mem _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩

theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : checkNodeS M target ngoal m60 guard binit K lanes = true) :
    checkNodeA M target ngoal m60 guard binit K lanes (mkInpwA M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [mkInpwA_tt]; exact dedupNat_nodup _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := mem_mkInpwA hw
    exact checkW_mkW (by rw [land_eq, land_eq, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((mkInpwA M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [mkInpwA_tt]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (dedupNat_mem _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := mem_mkInpwA hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)

theorem prove_submatS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefute p.1 (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes INP_ALL).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefute M K :=
  prove_submatA (A := INP_ALL) (checkNodeA_mk hchk) hL hRoots

theorem prove_submatAS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter (okRoot m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    SubRefuteFrom M A K :=
  prove_submatA (checkNodeA_mk hchk) hL hRoots

theorem prove_rootFreeS {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)}
    {A req : List ℕ}
    (hchk : checkNodeS M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1))
    (hRoots : (((mkInpwA M target lanes A).sublists.filter
      (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    RootFree M A K req :=
  prove_rootFree (checkNodeA_mk hchk) hL hRoots

theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl

theorem rootFree_of_subRefuteFrom {M K : ℕ} {A : List ℕ} (req : List ℕ) (h : SubRefuteFrom M A K) :
    RootFree M A K req := by
  intro zs S hle hS _ hpor
  exact h (build_subset (build_mono (liveTrace_to_build (livePor_to_trace hpor)) hle) hS)

def evalCase (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : Bool :=
  let target := TARGET_FULL &&& M
  let ngoal := M ^^^ target
  let m60 := 2 ^ (mkPairs M target (List.range NM)).length - 1
  let guard := packedGuard lanes.length
  let binit := packedBInit K lanes
  let inpw := mkInpwA M target lanes A
  checkNodeS M target ngoal m60 guard binit K lanes &&
    (((inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF M target ngoal m60 guard K s.ls s.pz s.ws))

theorem solveCase {M K : ℕ} {lanes : List (ℕ × ℕ)} {A req : List ℕ}
    (hL : ∀ p ∈ lanes, SubRefuteFrom p.1 A (p.2 - 1)) (h : evalCase M K lanes A req = true)
    : RootFree M A K req := by
  simp only [evalCase, Bool.and_eq_true] at h
  exact prove_rootFreeS h.1 hL h.2

theorem shrink {M K : ℕ} {A A' : List ℕ} (h : avMA M A ⊆ avMA M A')
    (p : SubRefuteFrom M A' K) : SubRefuteFrom M A K := fun q => p (build_subset q h)

end CircP

def gridAxis (code : Nat) (rows : Bool) : List (Nat × Nat) := (List.range 5).flatMap fun i =>
  let j := code / (8 ^ i) % 8
  if i == j then [] else (List.range 5).map fun h =>
    if rows then (5*i+h,5*j+h) else (5*h+i,5*h+j)
def gridSwap (x y : Nat) (tr : Bool) : List (Nat × Nat) :=
  let s := if tr then (List.range 5).flatMap (fun i => (List.range i).map (fun j => (5*i+j,5*j+i))) else []
  (s ++ gridAxis x true ++ gridAxis y false).reverse

theorem transportFullMask (xs : List (ℕ × ℕ)) {M M' k : ℕ}
    (hm : permGateWord xs M = M')
    (ht : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (ha : (avMA M INP_ALL).image (permGateWord xs) = avMA M' INP_ALL)
    (h : SubRefute M' k) : SubRefute M k :=
  subRefute_of_all (transportA xs hm ht ha (subRefuteFrom_all h))

theorem moveMask (r c : Nat) (t : Bool) {M M' k : Nat} (h : SubRefute M' k)
    (ok : permGateWord (gridSwap r c t) M = M' ∧ permGateWord (gridSwap r c t) (TARGET_FULL &&& M) = TARGET_FULL &&& M' ∧
      (avMA M INP_ALL).image (permGateWord (gridSwap r c t)) = avMA M' INP_ALL) : SubRefute M k :=
  transportFullMask _ ok.1 ok.2.1 ok.2.2 h

def passMask (m k t mask g b : Nat) (ls : List (Nat × Nat)) : Bool :=
  checkNodeS m t (m ^^^ t) mask g b k ls &&
    (((mkInpwA m t ls INP_ALL).sublists.filter (okRoot mask g b k)).map
      (fun l => (⟨0, Nat.sub b (sumC l), l⟩ : St))).all
      (fun s => !noptF m t (m ^^^ t) mask g k s.ls s.pz s.ws)

theorem proveMask {m k : Nat} (t mask g b : Nat) (ls : List (Nat × Nat))
    (hs : ∀ p ∈ ls, SubRefute p.1 (p.2 - 1)) (h : passMask m k t mask g b ls = true) : SubRefute m k :=
  by
    simp only [passMask, Bool.and_eq_true] at h
    exact prove_submatS h.1 hs h.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_198_2 : SubRefute 198 2 :=
  proveMask 130 15 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_231_3 : SubRefute 231 3 :=
  proveMask 131 511 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_363_1 : SubRefute 363 1 :=
  proveMask 3 255 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_462_2 : SubRefute 462 2 :=
  proveMask 130 255 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_495_3 : SubRefute 495 3 :=
  proveMask 131 32767 0 0 [] ball_nil (by decide +kernel)

lemma ub_5285_3 : SubRefute 5285 3 :=
  moveMask 18066 18065 true ub_231_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_6342_3 : SubRefute 6342 3 :=
  proveMask 6274 255 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_7399_5 : SubRefute 7399 5 :=
  proveMask 6275 1048575 0 0 [] ball_nil (by decide +kernel)

lemma ub_10570_1 : SubRefute 10570 1 :=
  moveMask 18137 18128 true ub_363_1 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_11627_3 : SubRefute 11627 3 :=
  proveMask 2051 262143 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_13741_3 : SubRefute 13741 3 :=
  proveMask 4225 262143 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_14798_4 : SubRefute 14798 4 :=
  proveMask 6274 1048575 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_24140823_6 : SubRefute 24140823 6 :=
  proveMask 1054723 34359738367 0 0 [] ball_nil (by decide +kernel)

lemma ub_15855_6 : SubRefute 15855 6 :=
  moveMask 18586 18570 false ub_24140823_6 (by decide +kernel)

lemma ub_20083_3 : SubRefute 20083 3 :=
  moveMask 18056 18568 false ub_11627_3 (by decide +kernel)

lemma ub_23254_4 : SubRefute 23254 4 :=
  moveMask 18056 18568 false ub_14798_4 (by decide +kernel)

lemma ub_24311_6 : SubRefute 24311 6 :=
  moveMask 18586 18058 false ub_24140823_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_32767_6 : SubRefute 32767 6 :=
  proveMask 6275 1125899906842623 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_236775_6 : SubRefute 236775 6 :=
  proveMask 235651 4294967295 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_492015_5 : SubRefute 492015 5 :=
  proveMask 229507 68719476735 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_507360_4 : SubRefute 507360 4 :=
  proveMask 235648 68719476735 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_24894487_7 : SubRefute 24894487 7 :=
  proveMask 1284099 0xffffffffffffffff 0 0 [] ball_nil (by decide +kernel)

lemma ub_507375_7 : SubRefute 507375 7 :=
  moveMask 18082 18570 false ub_24894487_7 (by decide +kernel)

lemma ub_642656_3 : SubRefute 642656 3 :=
  moveMask 18059 18568 false ub_11627_3 (by decide +kernel)

lemma ub_688821_4 : SubRefute 688821 4 :=
  moveMask 18120 18569 false ub_14798_4 (by decide +kernel)

lemma ub_709653_4 : SubRefute 709653 4 :=
  moveMask 18128 18569 false ub_14798_4 (by decide +kernel)

lemma ub_721622_4 : SubRefute 721622 4 :=
  moveMask 18120 18568 false ub_14798_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_754400_2 : SubRefute 754400 2 :=
  proveMask 229504 65535 0 0 [] ball_nil (by decide +kernel)

lemma ub_754423_5 : SubRefute 754423 5 :=
  moveMask 18056 18568 false ub_492015_5 (by decide +kernel)

lemma ub_777952_4 : SubRefute 777952 4 :=
  moveMask 18056 18568 false ub_507360_4 (by decide +kernel)

lemma ub_777975_7 : SubRefute 777975 7 :=
  moveMask 18082 18058 false ub_24894487_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_1047583_5 : SubRefute 1047583 5 :=
  proveMask 235523 72057594037927935 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_1048544_4 : SubRefute 1048544 4 :=
  proveMask 235648 18014398509481983 0 0 [] ball_nil (by decide +kernel)

lemma ub_3247104_3 : SubRefute 3247104 3 :=
  moveMask 18644 18066 false ub_6342_3 (by decide +kernel)

lemma ub_5243045_3 : SubRefute 5243045 3 :=
  moveMask 18064 18720 true ub_231_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_5248165_4 : SubRefute 5248165 4 :=
  proveMask 1052801 65535 0 0 [] ball_nil (by decide +kernel)

lemma ub_5411840_3 : SubRefute 5411840 3 :=
  moveMask 18644 18057 false ub_6342_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_5412000_4 : SubRefute 5412000 4 :=
  proveMask 1216640 32767 0 0 [] ball_nil (by decide +kernel)

lemma ub_6291654_2 : SubRefute 6291654 2 :=
  moveMask 18065 18578 true ub_462_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_6297798_3 : SubRefute 6297798 3 :=
  proveMask 6274 65535 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_7340263_5 : SubRefute 7340263 5 :=
  proveMask 1048707 1048575 0 0 [] ball_nil (by decide +kernel)

lemma ub_7347200_3 : SubRefute 7347200 3 :=
  moveMask 18594 18065 false ub_231_3 (by decide +kernel)

lemma ub_7347207_5 : SubRefute 7347207 5 :=
  moveMask 18594 18058 false ub_7399_5 (by decide +kernel)

lemma ub_7347424_5 : SubRefute 7347424 5 :=
  moveMask 18082 18058 false ub_7340263_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_7347431_7 : SubRefute 7347431 7 :=
  proveMask 1054851 68719476735 133152 137313 [(7347424,6),(7347207,6),(7399,6)] (bc ub_7347424_5 (bc ub_7347207_5 (bc ub_7399_5 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_7569632_3 : SubRefute 7569632 3 :=
  proveMask 1278080 1048575 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_7569639_6 : SubRefute 7569639 6 :=
  proveMask 1278083 34359738367 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_7576576_4 : SubRefute 7576576 4 :=
  proveMask 1284096 262143 0 0 [] ball_nil (by decide +kernel)

lemma ub_7576583_6 : SubRefute 7576583 6 :=
  moveMask 18082 18058 false ub_236775_6 (by decide +kernel)

lemma ub_7576800_6 : SubRefute 7576800 6 :=
  moveMask 18082 18058 false ub_7569639_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_7576807_8 : SubRefute 7576807 8 :=
  proveMask 1284227 18014398509481983 8521760 8525921 [(7576800,7),(7576583,7),(7569639,7),(7347431,8)] (bc ub_7576800_6 (bc ub_7576583_6 (bc ub_7569639_6 (bc ub_7347431_7 ball_nil)))) (by decide +kernel)

lemma ub_10485770_2 : SubRefute 10485770 2 :=
  moveMask 18720 18120 false ub_198_2 (by decide +kernel)

lemma ub_10486090_2 : SubRefute 10486090 2 :=
  moveMask 18137 18706 true ub_462_2 (by decide +kernel)

lemma ub_10496010_3 : SubRefute 10496010 3 :=
  moveMask 18137 18704 true ub_231_3 (by decide +kernel)

lemma ub_10813450_3 : SubRefute 10813450 3 :=
  moveMask 18137 18200 true ub_231_3 (by decide +kernel)

lemma ub_11534347_3 : SubRefute 11534347 3 :=
  moveMask 18137 18697 true ub_6342_3 (by decide +kernel)

lemma ub_11534699_4 : SubRefute 11534699 4 :=
  moveMask 18137 18706 true ub_14798_4 (by decide +kernel)

lemma ub_11545611_5 : SubRefute 11545611 5 :=
  moveMask 18708 18139 false ub_7399_5 (by decide +kernel)

lemma ub_11545963_6 : SubRefute 11545963 6 :=
  moveMask 18576 18084 true ub_24140823_6 (by decide +kernel)

lemma ub_11894795_4 : SubRefute 11894795 4 :=
  moveMask 18722 18660 true ub_7576576_4 (by decide +kernel)

lemma ub_11895136_4 : SubRefute 11895136 4 :=
  moveMask 18137 18200 true ub_14798_4 (by decide +kernel)

lemma ub_11895147_5 : SubRefute 11895147 5 :=
  moveMask 18073 18200 true ub_492015_5 (by decide +kernel)

lemma ub_11906048_5 : SubRefute 11906048 5 :=
  moveMask 18644 18139 false ub_7399_5 (by decide +kernel)

lemma ub_11906400_6 : SubRefute 11906400 6 :=
  moveMask 18576 18588 true ub_24140823_6 (by decide +kernel)

lemma ub_12595584_3 : SubRefute 12595584 3 :=
  moveMask 18074 18705 true ub_231_3 (by decide +kernel)

lemma ub_12976512_3 : SubRefute 12976512 3 :=
  moveMask 18074 18201 true ub_231_3 (by decide +kernel)

lemma ub_13631904_3 : SubRefute 13631904 3 :=
  moveMask 18700 18072 false ub_231_3 (by decide +kernel)

lemma ub_13631917_5 : SubRefute 13631917 5 :=
  moveMask 18060 18072 false ub_7340263_5 (by decide +kernel)

lemma ub_13644813_5 : SubRefute 13644813 5 :=
  moveMask 18068 18072 false ub_7340263_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_13645229_6 : SubRefute 13645229 6 :=
  proveMask 9441409 34359738367 0 0 [] ball_nil (by decide +kernel)

lemma ub_14057888_5 : SubRefute 14057888 5 :=
  moveMask 18636 18075 false ub_7399_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_14057901_6 : SubRefute 14057901 6 :=
  proveMask 9601153 68719476735 0 0 [] ball_nil (by decide +kernel)

lemma ub_14070784_5 : SubRefute 14070784 5 :=
  moveMask 18644 18075 false ub_7399_5 (by decide +kernel)

lemma ub_14070797_6 : SubRefute 14070797 6 :=
  moveMask 18064 18056 false ub_14057901_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_14071200_5 : SubRefute 14071200 5 :=
  proveMask 9605248 68719476735 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_14071213_7 : SubRefute 14071213 7 :=
  proveMask 9605249 72057594037927935 0 0 [] ball_nil (by decide +kernel)

lemma ub_14680078_2 : SubRefute 14680078 2 :=
  moveMask 18720 18120 false ub_462_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_14680526_4 : SubRefute 14680526 4 :=
  proveMask 8388738 262143 0 0 [] ball_nil (by decide +kernel)

lemma ub_14694414_5 : SubRefute 14694414 5 :=
  moveMask 18210 18129 false ub_7340263_5 (by decide +kernel)

lemma ub_14694848_5 : SubRefute 14694848 5 :=
  moveMask 18082 18122 false ub_7340263_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_14694862_6 : SubRefute 14694862 6 :=
  proveMask 8394882 34359738367 0 0 [] ball_nil (by decide +kernel)

lemma ub_15138830_5 : SubRefute 15138830 5 :=
  moveMask 18723 18129 false ub_7340263_5 (by decide +kernel)

lemma ub_15139264_5 : SubRefute 15139264 5 :=
  moveMask 18147 18122 false ub_7340263_5 (by decide +kernel)

lemma ub_15139278_6 : SubRefute 15139278 6 :=
  moveMask 18120 18056 false ub_14694862_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_15153600_5 : SubRefute 15153600 5 :=
  proveMask 8591488 68719476735 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_15153614_7 : SubRefute 15153614 7 :=
  proveMask 8591490 72057594037927935 0 0 [] ball_nil (by decide +kernel)

lemma ub_15728655_3 : SubRefute 15728655 3 :=
  moveMask 18649 18697 true ub_6297798_3 (by decide +kernel)

lemma ub_15729135_6 : SubRefute 15729135 6 :=
  moveMask 18649 18706 true ub_14694862_6 (by decide +kernel)

lemma ub_15744000_4 : SubRefute 15744000 4 :=
  moveMask 18633 18706 true ub_5248165_4 (by decide +kernel)

lemma ub_15744015_7 : SubRefute 15744015 7 :=
  moveMask 18649 18706 true ub_7347431_7 (by decide +kernel)

lemma ub_15744480_6 : SubRefute 15744480 6 :=
  moveMask 18633 18706 true ub_13645229_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_15744495_8 : SubRefute 15744495 8 :=
  proveMask 9443459 9223372036854775807 2233928386592 2303738648609 [(15744480,7),(15744015,8),(15729135,7),(15855,7),(14694862,7),(13645229,7),(11545963,7)] (bc ub_15744480_6 (bc ub_15744015_7 (bc ub_15729135_6 (bc ub_15855_6 (bc ub_14694862_6 (bc ub_13645229_6 (bc ub_11545963_6 ball_nil))))))) (by decide +kernel)

lemma ub_16220160_4 : SubRefute 16220160 4 :=
  moveMask 18572 18660 true ub_5412000_4 (by decide +kernel)

lemma ub_16220175_6 : SubRefute 16220175 6 :=
  moveMask 18201 18203 true ub_7569639_6 (by decide +kernel)

lemma ub_16220640_6 : SubRefute 16220640 6 :=
  moveMask 18201 18203 true ub_14057901_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_16220655_7 : SubRefute 16220655 7 :=
  proveMask 9666691 0xffffffffffffffff 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_16235520_6 : SubRefute 16235520 6 :=
  proveMask 9672704 34359738367 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_16235535_8 : SubRefute 16235535 8 :=
  proveMask 9672707 9223372036854775807 8521760 8783969 [(16235520,7),(16220175,7),(15744015,8),(14070797,7)] (bc ub_16235520_6 (bc ub_16220175_6 (bc ub_15744015_7 (bc ub_14070797_6 ball_nil)))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_16236000_8 : SubRefute 16236000 8 :=
  proveMask 9672832 0xffffffffffffffff 0 0 [] ball_nil (by decide +kernel)

lemma ub_19923571_3 : SubRefute 19923571 3 :=
  moveMask 18696 18569 false ub_11627_3 (by decide +kernel)

lemma ub_19942419_4 : SubRefute 19942419 4 :=
  moveMask 18594 18570 false ub_14798_4 (by decide +kernel)

lemma ub_20546144_3 : SubRefute 20546144 3 :=
  moveMask 18187 18569 false ub_11627_3 (by decide +kernel)

lemma ub_20564992_4 : SubRefute 20564992 4 :=
  moveMask 18146 18570 false ub_14798_4 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_20565600_4 : SubRefute 20565600 4 :=
  proveMask 1148928 4294967295 0 0 [] ball_nil (by decide +kernel)

lemma ub_22708896_4 : SubRefute 22708896 4 :=
  moveMask 18657 18577 false ub_14798_4 (by decide +kernel)

lemma ub_22729728_4 : SubRefute 22729728 4 :=
  moveMask 18146 18577 false ub_14798_4 (by decide +kernel)

lemma ub_23789590_3 : SubRefute 23789590 3 :=
  moveMask 18659 18570 false ub_11627_3 (by decide +kernel)

lemma ub_23790272_3 : SubRefute 23790272 3 :=
  moveMask 18211 18577 false ub_11627_3 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_24117984_2 : SubRefute 24117984 2 :=
  proveMask 1048704 4095 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_24141536_5 : SubRefute 24141536 5 :=
  proveMask 1054848 4294967295 0 0 [] ball_nil (by decide +kernel)

lemma ub_24870912_2 : SubRefute 24870912 2 :=
  moveMask 18208 18065 false ub_754400_2 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_24871648_5 : SubRefute 24871648 5 :=
  proveMask 1278080 34359738367 0 0 [] ball_nil (by decide +kernel)

lemma ub_24894464_5 : SubRefute 24894464 5 :=
  moveMask 18082 18577 false ub_492015_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_24871671_7 : SubRefute 24871671 7 :=
  proveMask 1278083 9223372036854775807 0 0 [] ball_nil (by decide +kernel)

lemma ub_24895200_7 : SubRefute 24895200 7 :=
  moveMask 18082 18058 false ub_24871671_7 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_24141559_7 : SubRefute 24141559 7 :=
  proveMask 1054851 1152921504606846975 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_24895223_9 : SubRefute 24895223 9 :=
  proveMask 1284227 (2^99 - 1) 34905131040 34922174561 [(24895200,8),(24894487,8),(24871671,8),(24141559,8),(777975,8),(7576807,9)] (bc ub_24895200_7 (bc ub_24894487_7 (bc ub_24871671_7 (bc ub_24141559_7 (bc ub_777975_7 (bc ub_7576807_8 ball_nil)))))) (by decide +kernel)

lemma ub_28339227_6 : SubRefute 28339227 6 :=
  moveMask 18184 18121 false ub_24140823_6 (by decide +kernel)

lemma ub_29223936_6 : SubRefute 29223936 6 :=
  moveMask 18203 18121 false ub_24140823_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_29224800_6 : SubRefute 29224800 6 :=
  proveMask 9537536 36028797018963967 0 0 [] ball_nil (by decide +kernel)

lemma ub_31359904_6 : SubRefute 31359904 6 :=
  moveMask 18715 18130 false ub_24140823_6 (by decide +kernel)

lemma ub_31388672_6 : SubRefute 31388672 6 :=
  moveMask 18203 18130 false ub_24140823_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_31389600_6 : SubRefute 31389600 6 :=
  proveMask 9605248 1152921504606846975 0 0 [] ball_nil (by decide +kernel)

lemma ub_31488960_5 : SubRefute 31488960 5 :=
  moveMask 18056 18059 false ub_24141536_5 (by decide +kernel)

lemma ub_32441280_5 : SubRefute 32441280 5 :=
  moveMask 18120 18059 false ub_24141536_5 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_32471070_6 : SubRefute 32471070 6 :=
  proveMask 8591362 1152921504606846975 0 0 [] ball_nil (by decide +kernel)

lemma ub_32472000_6 : SubRefute 32472000 6 :=
  moveMask 18057 18064 false ub_32471070_6 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_32538592_6 : SubRefute 32538592 6 :=
  proveMask 9443456 1125899906842623 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_33522656_7 : SubRefute 33522656 7 :=
  proveMask 9666688 18014398509481983 32 32 [(31359904,7)] (bc ub_31359904_6 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_33553408_7 : SubRefute 33553408 7 :=
  proveMask 9672704 72057594037927935 2080 2080 [(31388672,7),(16235520,7)] (bc ub_31388672_6 (bc ub_16235520_6 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_33521695_6 : SubRefute 33521695 6 :=
  proveMask 9666563 72057594037927935 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_32537631_7 : SubRefute 32537631 7 :=
  proveMask 9443331 18014398509481983 0 0 [] ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma ub_33553439_9 : SubRefute 33553439 9 :=
  proveMask 9672707 (2^99 - 1) 34905131040 34922436769 [(33553408,8),(33521695,7),(32537631,8),(32471070,7),(24894487,8),(16235535,9)] (bc ub_33553408_7 (bc ub_33521695_6 (bc ub_32537631_7 (bc ub_32471070_6 (bc ub_24894487_7 (bc ub_16235535_8 ball_nil)))))) (by decide +kernel)


abbrev X (m a k : ℕ) := SubRefuteFrom m (inpA a) k
abbrev E (m a k : ℕ) (q : List ℕ) := RootFree m (inpA a) k q
abbrev D (a : ℕ) (ls : List (ℕ × ℕ)) := ∀ p ∈ ls, X p.1 a (p.2 - 1)
theorem ee {a : ℕ} : D a [] := ball_nil
theorem cc {m a k ls} (h : X m a k) (t : D a ls) : D a ((m,k+1)::ls) := bc h t
theorem uu {m a k ls} (h : SubRefute m k) (t : D a ls) : D a ((m,k+1)::ls) := cc (subRefuteFrom_of_full a h) t
theorem ss {m a a' k ls} (h : X m a' k) (hx : avMA m (inpA a) ⊆ avMA m (inpA a')) (t : D a ls) :
    D a ((m,k+1)::ls) := cc (shrink hx h) t
theorem xx {m a k ls} (h : D a ls) (v : evalCase m k ls (inpA a) [] = true) : X m a k :=
  subRefuteFrom_of_rootFree (solveCase h v)
theorem zz {m a k q ls} (h : D a ls) (v : evalCase m k ls (inpA a) q = true) : E m a k q := solveCase h v


theorem moveCond {m m' a a' k k' : ℕ} (r c : ℕ) (tr : Bool) (h : X m' a' k')
    (ok : let xs := gridSwap r c tr
      permGateWord xs m = m' ∧ permGateWord xs (TARGET_FULL &&& m) = TARGET_FULL &&& m' ∧
      (avMA m (inpA a)).image (permGateWord xs) ⊆ avMA m' (inpA a') ∧ k ≤ k') : X m a k := by
  obtain ⟨hm, ht, ha, hk⟩ := ok
  intro hb
  have t := permGateWord_build (gridSwap r c tr) m (TARGET_FULL &&& m) k (avMA m (inpA a)) hb
  rw [hm, ht] at t
  exact h (build_mono (build_subset t ha) hk)

def rootsFor (M K : ℕ) (lanes : List (ℕ × ℕ)) (A req : List ℕ) : List St :=
  let target := TARGET_FULL &&& M
  let m60 := 2 ^ (mkPairs M target (List.range NM)).length - 1
  let guard := packedGuard lanes.length
  let binit := packedBInit K lanes
  let inpw := mkInpwA M target lanes A
  (inpw.sublists.filter (fun l => reqIn M req l && okRoot m60 guard binit K l)).map
    (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))


theorem shTransfer {α : Type} {p : α → Prop} {a b : α} (e : a = b) (h : p b) : p a := e.symm ▸ h
def fm (m : ℕ) := 2 ^ (mkPairs m (TARGET_FULL &&& m) (List.range NM)).length - 1
def ft (m : ℕ) (ln : List (ℕ × ℕ)) (k : ℕ) (s : St) :=
  !noptF m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) (fm m) (packedGuard ln.length) k s.ls s.pz s.ws
abbrev fl (m : ℕ) (ln : List (ℕ × ℕ)) (k : ℕ) (L : List St) := L.all (ft m ln k) = true
def fk (m : ℕ) (ln : List (ℕ × ℕ)) (k : ℕ) (L : List St) := L.flatMap (kidsL m (fm m) (packedGuard ln.length) k)
theorem fstep {m ln k L} (ng : L.all (fun s => !isGoalW (TARGET_FULL &&& m) s.ws) = true)
    (h : fl m ln (k+2) (fk m ln (k+2) L)) : fl m ln (k+3) L :=
  expand_refute m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) (fm m) (packedGuard ln.length) k L ng h
theorem fdone {m k a : ℕ} {qs : List ℕ} {ln : List (ℕ × ℕ)}
    (c : checkNodeS m (TARGET_FULL &&& m) (m ^^^ (TARGET_FULL &&& m)) (fm m) (packedGuard ln.length) (packedBInit k ln) k ln = true)
    (h : fl m ln k (rootsFor m k ln (inpA a) qs)) : evalCase m k ln (inpA a) qs = true :=
  by unfold evalCase; simp only [Bool.and_eq_true]; exact ⟨c,h⟩
theorem flink {m ln k} (L : List St) (s n : ℕ)
    (hi : fl m ln k ((L.drop s).take n)) (ht : fl m ln k (L.drop (s+n))) : fl m ln k (L.drop s) :=
  all_next L (ft m ln k) s n hi ht
abbrev qy17 : List (ℕ × ℕ) := [(7347431,8),(15744015,8),(15855,8),(11545963,7),(13645229,7),(14694862,7),(15729135,7),(15744480,7),(7399,7),(7340263,6),(7347207,6),(7347424,6),(11545611,6),(13631917,6),(13644813,6),(14694414,6),(14694848,6),(6297798,6),(11534699,6),(14680526,6),(14798,5),(5248165,5),(15744000,5),(495,5),(5285,5)]
abbrev vy17 := fl 15744495 qy17
abbrev uy17 := fk 15744495 qy17
abbrev sw0 : W := ⟨480,133955584,505390248594782236,126615552,505390248714057756,maskWord1,0,maskWord1⟩
abbrev sw1 : W := ⟨15360,35184237871104,1732766566610681952,28574283202560,1732788530939215968,((appendWord 274877923584 4398046773249) * 2^36),0,((appendWord 274877923584 4398046773249) * 2^36)⟩
abbrev sw2 : W := ⟨15728640,9223336852482686976,6931066266442727808,2292297025959493632,2292323465879028096,maskWord3,0,maskWord3⟩
abbrev sw3 : W := ⟨1049633,17979214137393663,649787462479005732,16712576742195675,665233401826003419,maskWord4,0,maskWord4⟩
abbrev sw4 : W := ⟨2099266,68585520640,2454752636031799432,50331840000,2454752668109958792,maskWord5,0,maskWord5⟩
abbrev sw5 : W := ⟨4198532,35115786567680,4638760496030679809,17454813675520,4638760289871463169,((appendWord 67108864 18014398509481985) * 2^18),0,((appendWord 67108864 18014398509481985) * 2^18)⟩
abbrev sx0 : St := ⟨0,(appendWord (appendWord 2263608 16322760985764454798) 2927773070087555105),[sw0,sw1,sw2,sw3,sw4,sw5]⟩
abbrev sw6 : W := ⟨8397064,9205357638345293824,1480071442313290834,7728176960567771136,7731067725103539282,maskWord8,0,maskWord8⟩
abbrev sx1 : St := ⟨0,(appendWord (appendWord 2198072 11711092284645204618) 1756555691994777632),[sw0,sw1,sw2,sw3,sw4,sw6]⟩
abbrev sx2 : St := ⟨0,(appendWord (appendWord 2263608 16322760710887612810) 1756555692011292704),[sw0,sw1,sw2,sw3,sw5,sw6]⟩
abbrev sx3 : St := ⟨0,(appendWord (appendWord 2198072 11784258465643913610) 1756555693068257312),[sw0,sw1,sw2,sw4,sw5,sw6]⟩
abbrev sx4 : St := ⟨0,(appendWord (appendWord 2198072 11711074692459159946) 1756555691994515488),[sw0,sw1,sw2,sw3,sw4,sw5,sw6]⟩
abbrev ey17 : List St := [sx0,sx1,sx2,sx3,sx4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy17 : rootsFor 15744495 9 qy17 (inpA 1022) [] = ey17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa1 : vy17 9 ((ey17.drop 0).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa2 : vy17 9 ((ey17.drop 2).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa3 : vy17 9 ((ey17.drop 3).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa4 : vy17 9 (ey17.drop 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa5 : vy17 9 ey17 := (flink ey17 0 2 fa1 (flink ey17 2 1 fa2 (flink ey17 3 1 fa3 fa4)))
abbrev qz22 : List (ℕ × ℕ) := [(7347431,8),(7576807,9),(15744015,8),(15744495,9),(16235535,9),(16236000,9),(7399,6),(15855,7),(236775,7),(507375,8),(7347207,6),(7347424,6),(7576583,7),(7576800,7),(11545611,6),(11545963,7),(11906048,6),(11906400,7),(13644813,6),(13645229,7),(14070784,6),(14070797,7),(14071213,8),(14694414,6),(14694848,6)]
abbrev vz22 := fl 16236015 qz22
abbrev uz22 := fk 16236015 qz22
abbrev sw7 : W := ⟨15,1048575,maskWord13,1045500,maskWord14,maskWord15,0,maskWord15⟩
abbrev sw8 : W := ⟨480,1072693248,maskWord16,1043333120,maskWord17,maskWord18,0,maskWord18⟩
abbrev sw9 : W := ⟨491520,0xfffffffc000000000000,maskWord19,0xdff7fdfc000000000000,maskWord20,maskWord21,0,maskWord21⟩
abbrev sw10 : W := ⟨15728640,(1048575 * 2^80),maskWord23,(261375 * 2^80),maskWord25,18300340252180480,0,18300340252180480⟩
abbrev sw11 : W := ⟨1082401,maskWord26,maskWord27,maskWord28,maskWord29,(65 * 2^138),0,(65 * 2^138)⟩
abbrev sw12 : W := ⟨2164802,0x3ff00000ffc00ffc00,maskWord31,0x2f700000bdc00bdc00,maskWord32,(17043521 * 2^108),0,(17043521 * 2^108)⟩
abbrev sw13 : W := ⟨4329604,0xffc00003ff003ff00000,maskWord34,0x7f800001fe001fe00000,maskWord35,(266305 * 2^84),0,(266305 * 2^84)⟩
abbrev sw14 : W := ⟨8659208,(1023 * 2^90),maskWord38,(813 * 2^90),maskWord40,0x41041001001000000041,0,0x41041001001000000041⟩
abbrev sx5 : St := ⟨0,maskWord41,[sw7,sw8,sw9,sw10,sw11,sw12,sw13,sw14]⟩
abbrev ez22 : List St := [sx5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz22 : rootsFor 16236015 10 qz22 (inpA 1019) [8659208,4329604,2164802,1082401,992,31] = ez22 := by decide +kernel
abbrev fb0 := ez22
abbrev svfb0 : List St := [sx5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb0 : fb0 = svfb0 := by decide +kernel
abbrev fc0 := uz22 9 svfb0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa7 : vz22 9 ((fc0.drop 0).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa8 : vz22 9 ((fc0.drop 7).take 14) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa9 : vz22 9 (fc0.drop 21) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa10 : vz22 9 fc0 := (flink fc0 0 7 fa7 (flink fc0 7 14 fa8 fa9))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa6 : vz22 10 fb0 := shTransfer (p := vz22 10) shfb0 (@fstep 16236015 qz22 7 svfb0 (by decide +kernel) fa10)
abbrev qz28 : List (ℕ × ℕ) := [(7576807,9),(16235535,9),(16236000,9),(11906048,7),(11906400,8),(15139278,8),(16220655,9),(236775,7)]
abbrev vz28 := fl 16236015 qz28
abbrev uz28 := fk 16236015 qz28
abbrev sw15 : W := ⟨15,1048575,maskWord13,1045500,maskWord14,17043456,0,17043456⟩
abbrev sw16 : W := ⟨480,1072693248,maskWord16,1043333120,maskWord17,262208,0,262208⟩
abbrev sw17 : W := ⟨15360,1125898833100800,maskWord42,1020242637619200,maskWord43,69793218560,0,69793218560⟩
abbrev sw18 : W := ⟨15728640,(1048575 * 2^80),maskWord23,(261375 * 2^80),maskWord25,4398046511104,0,4398046511104⟩
abbrev sw19 : W := ⟨1082401,maskWord26,maskWord27,maskWord28,maskWord29,1073741824,0,1073741824⟩
abbrev sw20 : W := ⟨4329604,0xffc00003ff003ff00000,maskWord34,0x7f800001fe001fe00000,maskWord35,17039360,0,17039360⟩
abbrev sw21 : W := ⟨8659208,(1023 * 2^90),maskWord38,(813 * 2^90),maskWord40,4398046511105,0,4398046511105⟩
abbrev sx6 : St := ⟨0,147369463253024,[sw15,sw16,sw17,sw18,sw19,sw20,sw21]⟩
abbrev ez28 : List St := [sx6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz28 : rootsFor 16236015 10 qz28 (inpA 951) [1082401,31744,992,31] = ez28 := by decide +kernel
abbrev fb1 := ez28
abbrev svfb1 : List St := [sx6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb1 : fb1 = svfb1 := by decide +kernel
abbrev fc1 := uz28 9 svfb1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa12 : vz28 9 ((fc1.drop 0).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa13 : vz28 9 (fc1.drop 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa14 : vz28 9 fc1 := (flink fc1 0 3 fa12 fa13)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa11 : vz28 10 fb1 := shTransfer (p := vz28 10) shfb1 (@fstep 16236015 qz28 7 svfb1 (by decide +kernel) fa14)
abbrev qz31 : List (ℕ × ℕ) := [(7576807,9),(16235535,9),(16236000,9),(15139278,8),(16220655,9),(236775,7),(507375,8),(7347431,8),(7569639,7),(7576583,7),(7576800,7),(11906048,6),(11906400,7),(14057888,6),(14057901,7)]
abbrev vz31 := fl 16236015 qz31
abbrev uz31 := fk 16236015 qz31
abbrev sw22 : W := ⟨15,1048575,maskWord13,1045500,maskWord14,0x41041000000000001000,0,0x41041000000000001000⟩
abbrev sw23 : W := ⟨480,1072693248,maskWord16,1043333120,maskWord17,73804990693347688512,0,73804990693347688512⟩
abbrev sw24 : W := ⟨15360,1125898833100800,maskWord42,1020242637619200,maskWord43,((appendWord 4 1152921505680588865) * 2^18),0,((appendWord 4 1152921505680588865) * 2^18)⟩
abbrev sw25 : W := ⟨15728640,(1048575 * 2^80),maskWord23,(261375 * 2^80),maskWord25,69793218560,0,69793218560⟩
abbrev sw26 : W := ⟨1082401,maskWord26,maskWord27,maskWord28,maskWord29,262144,0,262144⟩
abbrev sw27 : W := ⟨2164802,0x3ff00000ffc00ffc00,maskWord31,0x2f700000bdc00bdc00,maskWord32,(65 * 2^78),0,(65 * 2^78)⟩
abbrev sw28 : W := ⟨4329604,0xffc00003ff003ff00000,maskWord34,0x7f800001fe001fe00000,maskWord35,0x1040000000000000000,0,0x1040000000000000000⟩
abbrev sw29 : W := ⟨8659208,(1023 * 2^90),maskWord38,(813 * 2^90),maskWord40,1171221777213292545,0,1171221777213292545⟩
abbrev sx7 : St := ⟨0,(appendWord 35152262 1756832768907675680),[sw22,sw23,sw24,sw25,sw26,sw27,sw28,sw29]⟩
abbrev ez31 : List St := [sx7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz31 : rootsFor 16236015 10 qz31 (inpA 1015) [8659208,4329604,2164802,1082401,31744,992,31] = ez31 := by decide +kernel
abbrev fb2 := ez31
abbrev svfb2 : List St := [sx7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb2 : fb2 = svfb2 := by decide +kernel
abbrev fc2 := uz31 9 svfb2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa16 : vz31 9 ((fc2.drop 0).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa17 : vz31 9 ((fc2.drop 3).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa18 : vz31 9 ((fc2.drop 10).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa19 : vz31 9 (fc2.drop 14) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa20 : vz31 9 fc2 := (flink fc2 0 3 fa16 (flink fc2 3 7 fa17 (flink fc2 10 4 fa18 fa19)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa15 : vz31 10 fb2 := shTransfer (p := vz31 10) shfb2 (@fstep 16236015 qz31 7 svfb2 (by decide +kernel) fa20)
abbrev qy100 : List (ℕ × ℕ) := [(14694414,7),(14694848,7),(10496330,6),(12595596,6),(14680526,6),(14798,5),(10486090,5),(10496010,5)]
abbrev vy100 := fl 14694862 qy100
abbrev uy100 := fk 14694862 qy100
abbrev sw30 : W := ⟨14,127,811647363,124,811647484,64,0,64⟩
abbrev sw31 : W := ⟨448,16256,3246589452,14720,3246602636,4398046511105,0,4398046511105⟩
abbrev sw32 : W := ⟨14336,268419072,4328785936,234602496,4529571856,68736253952,0,68736253952⟩
abbrev sw33 : W := ⟨2099266,2080895,9739768356,1491035,9740669531,262144,0,262144⟩
abbrev sw34 : W := ⟨4198532,266354560,17585692865,130031360,17579401025,4466765991936,0,4466765991936⟩
abbrev sx8 : St := ⟨0,147441420998688,[sw30,sw31,sw32,sw33,sw34]⟩
abbrev sw35 : W := ⟨8397064,34091302912,7034277146,27111981056,27166936346,0,0,0⟩
abbrev sx9 : St := ⟨0,151908186990624,[sw30,sw31,sw32,sw33,sw35]⟩
abbrev sx10 : St := ⟨0,147441421260832,[sw30,sw31,sw32,sw34,sw35]⟩
abbrev sx11 : St := ⟨0,147441420998688,[sw30,sw31,sw32,sw33,sw34,sw35]⟩
abbrev ey100 : List St := [sx8,sx9,sx10,sx11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy100 : rootsFor 14694862 8 qy100 (inpA 1007) [] = ey100 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa21 : vy100 8 ((ey100.drop 0).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa22 : vy100 8 (ey100.drop 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa23 : vy100 8 ey100 := (flink ey100 0 3 fa21 fa22)
abbrev qz45 : List (ℕ × ℕ) := [(7347431,8),(7576807,9),(15744015,8),(15744495,9),(16235535,9),(16236000,9),(7347207,7),(7399,6),(15855,7),(236775,7),(507375,8),(7340263,6),(7347424,6),(7569639,7),(7576583,7),(7576800,7),(11545611,6),(11545963,7),(11906048,6),(11906400,7),(13631917,6),(13644813,6),(13645229,7),(14057888,6),(14057901,7)]
abbrev vz45 := fl 16236015 qz45
abbrev uz45 := fk 16236015 qz45
abbrev sw36 : W := ⟨15,1048575,maskWord13,1045500,maskWord14,maskWord47,0,maskWord47⟩
abbrev sw37 : W := ⟨480,1072693248,maskWord16,1043333120,maskWord17,((appendWord 1125904202858752 16781313) * 2^12),0,((appendWord 1125904202858752 16781313) * 2^12)⟩
abbrev sw38 : W := ⟨15360,1125898833100800,maskWord42,1020242637619200,maskWord43,((appendWord 16640 18014398509486081) * 2^66),0,((appendWord 16640 18014398509486081) * 2^66)⟩
abbrev sw39 : W := ⟨491520,0xfffffffc000000000000,maskWord19,0xdff7fdfc000000000000,maskWord20,maskWord50,0,maskWord50⟩
abbrev sw40 : W := ⟨15728640,(1048575 * 2^80),maskWord23,(261375 * 2^80),maskWord25,1171221776139550720,0,1171221776139550720⟩
abbrev sw41 : W := ⟨2164802,0x3ff00000ffc00ffc00,maskWord31,0x2f700000bdc00bdc00,maskWord32,(17043521 * 2^120),0,(17043521 * 2^120)⟩
abbrev sw42 : W := ⟨4329604,0xffc00003ff003ff00000,maskWord34,0x7f800001fe001fe00000,maskWord35,(266305 * 2^96),0,(266305 * 2^96)⟩
abbrev sw43 : W := ⟨8659208,(1023 * 2^90),maskWord38,(813 * 2^90),maskWord40,(appendWord 68174084 18018865275469889),0,(appendWord 68174084 18018865275469889)⟩
abbrev sx12 : St := ⟨0,(appendWord (appendWord 2197016 7027331075698876806) 1756832699114457120),[sw36,sw37,sw38,sw39,sw40,sw41,sw42,sw43]⟩
abbrev ez45 : List St := [sx12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz45 : rootsFor 16236015 10 qz45 (inpA 991) [32505856,1015808,31744,992,31] = ez45 := by decide +kernel
abbrev fb3 := ez45
abbrev svfb3 : List St := [sx12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb3 : fb3 = svfb3 := by decide +kernel
abbrev fc3 := uz45 9 svfb3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa25 : vz45 9 ((fc3.drop 0).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa26 : vz45 9 ((fc3.drop 8).take 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa27 : vz45 9 (fc3.drop 21) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa28 : vz45 9 fc3 := (flink fc3 0 8 fa25 (flink fc3 8 13 fa26 fa27))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa24 : vz45 10 fb3 := shTransfer (p := vz45 10) shfb3 (@fstep 16236015 qz45 7 svfb3 (by decide +kernel) fa28)
abbrev qz46 : List (ℕ × ℕ) := [(7347431,8),(7576807,9),(15744015,8),(15744495,9),(16235535,9),(16236000,9),(7399,6),(15855,7),(236775,7),(507375,8),(7340263,6),(7347207,6),(7347424,6),(7569639,7),(7576583,7),(7576800,7),(11545611,6),(11545963,7),(11906048,6),(11906400,7),(14694414,6),(14694848,6),(14694862,7),(15138830,6),(15139264,6)]
abbrev vz46 := fl 16236015 qz46
abbrev uz46 := fk 16236015 qz46
abbrev sw44 : W := ⟨15,1048575,maskWord13,1045500,maskWord14,maskWord55,0,maskWord55⟩
abbrev sw45 : W := ⟨480,1072693248,maskWord16,1043333120,maskWord17,maskWord56,0,maskWord56⟩
abbrev sw46 : W := ⟨15360,1125898833100800,maskWord42,1020242637619200,maskWord43,((appendWord 1064960 262145) * 2^60),0,((appendWord 1064960 262145) * 2^60)⟩
abbrev sw47 : W := ⟨491520,0xfffffffc000000000000,maskWord19,0xdff7fdfc000000000000,maskWord20,maskWord58,0,maskWord58⟩
abbrev sw48 : W := ⟨1082401,maskWord26,maskWord27,maskWord28,maskWord29,(17043521 * 2^120),0,(17043521 * 2^120)⟩
abbrev sw49 : W := ⟨8659208,(1023 * 2^90),maskWord38,(813 * 2^90),maskWord40,(appendWord 68174084 1153203048303034433),0,(appendWord 68174084 1153203048303034433)⟩
abbrev sx13 : St := ⟨0,maskWord41,[sw44,sw45,sw46,sw47,sw10,sw48,sw42,sw49]⟩
abbrev ez46 : List St := [sx13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz46 : rootsFor 16236015 10 qz46 (inpA 959) [1082401,32505856,1015808,31744,992,31] = ez46 := by decide +kernel
abbrev fb4 := ez46
abbrev svfb4 : List St := [sx13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb4 : fb4 = svfb4 := by decide +kernel
abbrev fc4 := uz46 9 svfb4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa30 : vz46 9 ((fc4.drop 0).take 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa31 : vz46 9 (fc4.drop 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa32 : vz46 9 fc4 := (flink fc4 0 11 fa30 fa31)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa29 : vz46 10 fb4 := shTransfer (p := vz46 10) shfb4 (@fstep 16236015 qz46 7 svfb4 (by decide +kernel) fa32)
abbrev qy122 : List (ℕ × ℕ) := [(14694414,7),(14694848,7),(14680526,6),(14798,5),(10496330,5),(12595596,5),(14680078,5),(14680512,5),(14694400,5),(6342,4),(6297798,4),(10496010,4),(12595584,4),(10485770,4),(10486090,4),(10496000,4),(10496320,4),(12583296,4),(12583308,4),(12595200,4),(12595212,4),(198,3),(462,3),(6291654,3),(10570,2)]
abbrev vy122 := fl 14694862 qy122
abbrev uy122 := fk 14694862 qy122
abbrev sw50 : W := ⟨14,127,811647363,124,811647484,(appendWord 1126179146825984 285873023221824),0,(appendWord 1126179146825984 285873023221824)⟩
abbrev sw51 : W := ⟨448,16256,3246589452,14720,3246602636,(appendWord 73183494011895812 281543696187393),0,(appendWord 73183494011895812 281543696187393)⟩
abbrev sw52 : W := ⟨14336,268419072,4328785936,234602496,4529571856,maskWord62,0,maskWord62⟩
abbrev sw53 : W := ⟨2099266,2080895,9739768356,1491035,9740669531,((appendWord 68174080 4398046511105) * 2^30),0,((appendWord 68174080 4398046511105) * 2^30)⟩
abbrev sw54 : W := ⟨4198532,266354560,17585692865,130031360,17579401025,maskWord64,0,maskWord64⟩
abbrev sx14 : St := ⟨0,(appendWord (appendWord 2462281 2487720247791477386) 5269640479364749344),[sw50,sw51,sw52,sw53,sw54]⟩
abbrev sw55 : W := ⟨14680064,34091302912,25972715616,8321499136,8524410976,maskWord66,0,maskWord66⟩
abbrev sx15 : St := ⟨0,(appendWord (appendWord 2397769 2487738114856493706) 5251630547620997152),[sw50,sw51,sw55,sw53,sw54]⟩
abbrev sx16 : St := ⟨0,(appendWord (appendWord 2396728 16395961797085536910) 5251907624551192609),[sw50,sw52,sw55,sw53,sw54]⟩
abbrev sx17 : St := ⟨0,(appendWord (appendWord 2396728 16323904482220467082) 5251911953878227040),[sw51,sw52,sw55,sw53,sw54]⟩
abbrev sx18 : St := ⟨0,(appendWord (appendWord 2396728 16322778303073641098) 5251626080855005216),[sw50,sw51,sw52,sw55,sw53,sw54]⟩
abbrev ey122 : List St := [sx14,sx15,sx16,sx17,sx18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy122 : rootsFor 14694862 8 qy122 (inpA 767) [] = ey122 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa33 : vy122 8 ((ey122.drop 0).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa34 : vy122 8 (ey122.drop 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa35 : vy122 8 ey122 := (flink ey122 0 3 fa33 fa34)
abbrev qz49 : List (ℕ × ℕ) := [(7347431,8),(7576807,9),(15744015,8),(15744495,9),(16235535,9),(16236000,9),(7399,6),(15855,7),(236775,7),(507375,8),(7340263,6),(7347207,6),(7347424,6),(7569639,7),(7576583,7),(7576800,7),(11545611,6),(11545963,7),(11906048,6),(11906400,7),(13631917,6),(13644813,6),(13645229,7),(14057888,6),(14057901,7),(14070784,6),(14070797,7),(14071213,8),(14694414,6),(14694848,6),(14694862,7),(15138830,6),(15139264,6),(15139278,7),(15153614,8),(15729135,7),(15744480,7),(16220175,7),(16220640,7),(16220655,8)]
abbrev vz49 := fl 16236015 qz49
abbrev uz49 := fk 16236015 qz49
abbrev sw56 : W := ⟨15,1048575,maskWord13,1045500,maskWord14,maskWord71,0,maskWord71⟩
abbrev sw57 : W := ⟨480,1072693248,maskWord16,1043333120,maskWord17,maskWord72,0,maskWord72⟩
abbrev sw58 : W := ⟨15360,1125898833100800,maskWord42,1020242637619200,maskWord43,maskWord73,0,maskWord73⟩
abbrev sw59 : W := ⟨491520,0xfffffffc000000000000,maskWord19,0xdff7fdfc000000000000,maskWord20,maskWord74,0,maskWord74⟩
abbrev sw60 : W := ⟨1082401,maskWord26,maskWord27,maskWord28,maskWord29,(69810262081 * 2^168),0,(69810262081 * 2^168)⟩
abbrev sw61 : W := ⟨2164802,0x3ff00000ffc00ffc00,maskWord31,0x2f700000bdc00bdc00,maskWord32,(4467856773185 * 2^120),0,(4467856773185 * 2^120)⟩
abbrev sx19 : St := ⟨0,(appendWord (appendWord (appendWord 147439273515105 9662580229085955608) 7027331075698876806) 1756832767833933856),[sw56,sw57,sw58,sw59,sw10,sw60,sw61,sw42,sw49]⟩
abbrev ez49 : List St := [sx19]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz49 : rootsFor 16236015 10 qz49 (inpA 1023) [8659208,4329604,2164802,1082401,32505856,1015808,31744,992,31] = ez49 := by decide +kernel
abbrev fb5 := ez49
abbrev svfb5 : List St := [sx19]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb5 : fb5 = svfb5 := by decide +kernel
abbrev fc5 := uz49 9 svfb5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa37 : vz49 9 ((fc5.drop 0).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa38 : vz49 9 ((fc5.drop 7).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa39 : vz49 9 ((fc5.drop 10).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa40 : vz49 9 ((fc5.drop 18).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa41 : vz49 9 ((fc5.drop 20).take 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa42 : vz49 9 ((fc5.drop 31).take 27) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa43 : vz49 9 (fc5.drop 58) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa44 : vz49 9 fc5 := (flink fc5 0 7 fa37 (flink fc5 7 3 fa38 (flink fc5 10 8 fa39 (flink fc5 18 2 fa40 (flink fc5 20 11 fa41 (flink fc5 31 27 fa42 fa43))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa36 : vz49 10 fb5 := shTransfer (p := vz49 10) shfb5 (@fstep 16236015 qz49 7 svfb5 (by decide +kernel) fa44)
abbrev qy134 : List (ℕ × ℕ) := [(15744495,10),(24141559,9),(28340091,9),(32506879,9),(32537631,9),(7347431,8),(15744015,8),(15855,8),(24311,8),(32767,8),(31488990,8),(11545963,7),(13645229,7),(14694862,7),(15729135,7)]
abbrev vy134 := fl 32538623 qy134
abbrev uy134 := fk 32538623 qy134
abbrev sw62 : W := ⟨992,549688705024,(appendWord 1966320 540497934036172920),541635641344,(appendWord 1966320 540498467618750584),68736253952,0,68736253952⟩
abbrev sw63 : W := ⟨31744,36893487597663289344,(appendWord 14681856 4035717907470091136),32857769750330081280,(appendWord 14681857 14411025736757412736),((appendWord 4 1) * 2^18),0,((appendWord 4 1) * 2^18)⟩
abbrev sw64 : W := ⟨32505856,(67108863 * 2^65),((appendWord 114702 31529046152110087) * 2^10),(8381439 * 2^65),((appendWord 16369 18442244322842697735) * 2^10),18300271532703744,0,18300271532703744⟩
abbrev sw65 : W := ⟨1049633,0x3ffe0000000000001fff,(appendWord 2228496 612564325240995976),0x3eee0000000000001f77,(appendWord 2244334 612564325241003895),0x40001000000000000000,0,0x40001000000000000000⟩
abbrev sw66 : W := ⟨2099266,4503049938657280,(appendWord 17041440 4684315428313498640),3931303883694080,(appendWord 17041440 4687674986142229520),0x1000000000000000000,0,0x1000000000000000000⟩
abbrev sw67 : W := ⟨4198532,36888985097480437760,(appendWord 33574914 9229002223667652609),27661109323492229120,(appendWord 33574915 9215491699462121473),73786976294838210560,0,73786976294838210560⟩
abbrev sw68 : W := ⟨8397064,(8191 * 2^78),(appendWord 4751940 1306203340587417890),(7901 * 2^78),(appendWord 129450564 1306203340587417890),281476050452544,0,281476050452544⟩
abbrev sx20 : St := ⟨0,(appendWord 36217482 1756551293930965024),[sw62,sw63,sw64,sw65,sw66,sw67,sw68]⟩
abbrev ey134 : List St := [sx20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy134 : rootsFor 32538623 10 qy134 (inpA 510) [] = ey134 := by decide +kernel
abbrev fb6 := ey134
abbrev svfb6 : List St := [sx20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb6 : fb6 = svfb6 := by decide +kernel
abbrev fc6 := uy134 9 svfb6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa46 : vy134 9 ((fc6.drop 0).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa47 : vy134 9 ((fc6.drop 1).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa48 : vy134 9 ((fc6.drop 2).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa49 : vy134 9 ((fc6.drop 5).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa50 : vy134 9 (fc6.drop 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa51 : vy134 9 fc6 := (flink fc6 0 1 fa46 (flink fc6 1 1 fa47 (flink fc6 2 3 fa48 (flink fc6 5 4 fa49 fa50))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa45 : vy134 10 fb6 := shTransfer (p := vy134 10) shfb6 (@fstep 32538623 qy134 7 svfb6 (by decide +kernel) fa51)
abbrev qy135 : List (ℕ × ℕ) := [(16236000,9),(24895200,8),(33522656,8),(33553408,8),(7576800,7),(11906400,7),(15744480,7),(16220640,7),(16235520,7),(29223936,7),(29224800,7),(31359904,7),(31388672,7),(31389600,7),(32472000,7),(32538592,7),(7347424,6),(11906048,6),(14057888,6),(14070784,6),(14071200,6),(14694848,6),(15139264,6),(15153600,6),(24141536,6),(24871648,6),(24894464,6),(31488960,6),(32441280,6),(507360,5),(777952,5),(1048544,5),(5412000,5),(7576576,5),(11895136,5),(15744000,5),(16220160,5),(20564992,5),(20565600,5),(22708896,5)]
abbrev vy135 := fl 33554400 qy135
abbrev uy135 := fk 33554400 qy135
abbrev sw69 : W := ⟨31744,68719472640,(appendWord 117469191 31532895852494960),66839965696,(appendWord 117469191 31532960812953712),maskWord100,0,maskWord100⟩
abbrev sw70 : W := ⟨1015808,0xfffffffff000000000,(appendWord 402751512 108112785779982720),0xe7fe7fe7f000000000,(appendWord 402751719 18338631232098140544),maskWord103,0,maskWord103⟩
abbrev sw71 : W := ⟨32505856,(16777215 * 2^72),((appendWord 7341824 8072421338238709767) * 2^9),(2093567 * 2^72),((appendWord 1046783 17295793375093485575) * 2^9),(4161 * 2^174),0,(4161 * 2^174)⟩
abbrev sw72 : W := ⟨1082400,(281406257238015 * 2^36),(appendWord 17830145 1157707747727314961),(140119013066743 * 2^37),(appendWord 18869761 1157986817522339857),((appendWord 1064960 18300271532703745) * 2^84),0,((appendWord 1064960 18300271532703745) * 2^84)⟩
abbrev sw73 : W := ⟨2164800,1152640029646909440,(appendWord 539099680 2450556477679608322),1007961891615526912,(appendWord 539099680 3313840231263752706),maskWord116,0,maskWord116⟩
abbrev sw74 : W := ⟨4329600,0xfff000000fff000fff,((appendWord 1048832 1153203048319815681) * 2^10),0xbff000000bff000bff,(appendWord 1074004159 17582123365525621759),maskWord119,0,maskWord119⟩
abbrev sw75 : W := ⟨8659200,(4095 * 2^84),(appendWord 172008458 4657859187354255524),(3931 * 2^84),(appendWord 4121994250 4657859187354255524),maskWord124,0,maskWord124⟩
abbrev sx21 : St := ⟨0,(appendWord (appendWord (appendWord 147509100816610 10243685318773541400) 7100514844521554306) 1757114243901425696),[sw69,sw70,sw71,sw72,sw73,sw74,sw75]⟩
abbrev ey135 : List St := [sx21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy135 : rootsFor 33554400 9 qy135 (inpA 1021) [] = ey135 := by decide +kernel
abbrev fb7 := ey135
abbrev svfb7 : List St := [sx21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb7 : fb7 = svfb7 := by decide +kernel
abbrev fc7 := uy135 8 svfb7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa53 : vy135 8 ((fc7.drop 0).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa54 : vy135 8 ((fc7.drop 5).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa55 : vy135 8 ((fc7.drop 13).take 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa56 : vy135 8 (fc7.drop 26) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa57 : vy135 8 fc7 := (flink fc7 0 5 fa53 (flink fc7 5 8 fa54 (flink fc7 13 13 fa55 fa56)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa52 : vy135 9 fb7 := shTransfer (p := vy135 9) shfb7 (@fstep 33554400 qy135 6 svfb7 (by decide +kernel) fa57)
abbrev qz60 : List (ℕ × ℕ) := [(16236015,11),(24895223,10),(15729135,9),(15744495,10),(16220655,10),(24871671,9),(33554400,10),(24311,7),(777975,8),(7347431,8),(7576807,9),(16236000,9),(24895200,8),(31359904,7),(33522656,8)]
abbrev vz60 := fl 33554431 qz60
abbrev uz60 := fk 33554431 qz60
abbrev sw76 : W := ⟨8659231,(appendWord (32767 * 2^71) 1073741823),maskWord127,(appendWord (3931 * 2^74) 1030519512),maskWord129,0x1000000000000000000,0,0x1000000000000000000⟩
abbrev sw77 : W := ⟨31744,0x7ffffffe00000000000,maskWord130,0x7c7ff8fe00000000000,maskWord131,((appendWord 260 266241) * 2^12),0,((appendWord 260 266241) * 2^12)⟩
abbrev sw78 : W := ⟨1015808,(35184372088831 * 2^75),maskWord134,(31885736539135 * 2^75),maskWord136,18018796556259328,0,18018796556259328⟩
abbrev sw79 : W := ⟨32505856,(1073741823 * 2^120),maskWord138,(134189055 * 2^120),maskWord140,285873023221760,0,285873023221760⟩
abbrev sw80 : W := ⟨1082401,maskWord141,maskWord142,maskWord143,maskWord144,0,0,0⟩
abbrev sw81 : W := ⟨2164802,maskWord145,maskWord146,maskWord147,maskWord148,0x40000000000000000000,0,0x40000000000000000000⟩
abbrev sw82 : W := ⟨4329604,maskWord149,maskWord150,maskWord151,maskWord152,0,0,0⟩
abbrev sx22 : St := ⟨8659231,maskWord153,[sw76,sw77,sw78,sw79,sw80,sw81,sw82]⟩
abbrev sw83 : W := ⟨1113121,maskWord154,maskWord155,maskWord156,maskWord157,0,0,0⟩
abbrev sw84 : W := ⟨31,1073741823,maskWord158,1073512440,maskWord159,(285942816440321 * 2^36),0,(285942816440321 * 2^36)⟩
abbrev sw85 : W := ⟨8659208,(32767 * 2^135),maskWord162,(31453 * 2^135),maskWord164,0x1001041040040000040,0,0x1001041040040000040⟩
abbrev sx23 : St := ⟨1113121,maskWord153,[sw83,sw84,sw78,sw79,sw81,sw82,sw85]⟩
abbrev sx24 : St := ⟨1113121,maskWord153,[sw83,sw80,sw84,sw78,sw79,sw81,sw82,sw85]⟩
abbrev sw86 : W := ⟨4357252,((appendWord 67106816 35184372088831) * 2^30),(appendWord (appendWord 1163427 9315417163233495608) 1472722022059516801),((appendWord 24246272 12712417406527) * 2^31),(appendWord (appendWord 1163427 9347498713508744647) 16974022051171967873),0,0,0⟩
abbrev sx25 : St := ⟨4357252,maskWord153,[sw86,sw82,sw84,sw78,sw79,sw80,sw81,sw85]⟩
abbrev sw87 : W := ⟨5214340,((appendWord 67108863 18446744072635842559) * 2^30),(appendWord (appendWord 1441964 96830347016145600) 1549285552258329601),((appendWord 22018719 17672101297228098047) * 2^31),(appendWord (appendWord 1441964 119342435097638207) 16537276104042392577),0,0,0⟩
abbrev sx26 : St := ⟨5214340,maskWord153,[sw87,sw82,sw84,sw77,sw79,sw80,sw81,sw85]⟩
abbrev sx27 : St := ⟨0,maskWord153,[sw84,sw77,sw78,sw79,sw80,sw81,sw82,sw85]⟩
abbrev ez60 : List St := [sx27]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz60 : rootsFor 33554431 11 qz60 (inpA 509) [31] = ez60 := by decide +kernel
abbrev fb8 := ez60
abbrev svfb8 : List St := [sx27]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb8 : fb8 = svfb8 := by decide +kernel
abbrev fc8 := uz60 10 svfb8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa59 : vz60 10 ((fc8.drop 0).take 1) := by decide +kernel
abbrev fb9 := ((fc8.drop 1).take 1)
abbrev svfb9 : List St := [sx22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb9 : fb9 = svfb9 := by decide +kernel
abbrev fc9 := uz60 9 svfb9
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa61 : vz60 9 ((fc9.drop 0).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa62 : vz60 9 ((fc9.drop 3).take 17) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa63 : vz60 9 (fc9.drop 20) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa64 : vz60 9 fc9 := (flink fc9 0 3 fa61 (flink fc9 3 17 fa62 fa63))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa60 : vz60 10 fb9 := shTransfer (p := vz60 10) shfb9 (@fstep 33554431 qz60 7 svfb9 (by decide +kernel) fa64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa65 : vz60 10 ((fc8.drop 2).take 1) := by decide +kernel
abbrev fb10 := ((fc8.drop 3).take 1)
abbrev svfb10 : List St := [sx23]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb10 : fb10 = svfb10 := by decide +kernel
abbrev fc10 := uz60 9 svfb10
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa67 : vz60 9 ((fc10.drop 0).take 19) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa68 : vz60 9 (fc10.drop 19) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa69 : vz60 9 fc10 := (flink fc10 0 19 fa67 fa68)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa66 : vz60 10 fb10 := shTransfer (p := vz60 10) shfb10 (@fstep 33554431 qz60 7 svfb10 (by decide +kernel) fa69)
abbrev fb11 := ((fc8.drop 4).take 1)
abbrev svfb11 : List St := [sx24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb11 : fb11 = svfb11 := by decide +kernel
abbrev fc11 := uz60 9 svfb11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa71 : vz60 9 ((fc11.drop 0).take 17) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa72 : vz60 9 (fc11.drop 17) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa73 : vz60 9 fc11 := (flink fc11 0 17 fa71 fa72)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa70 : vz60 10 fb11 := shTransfer (p := vz60 10) shfb11 (@fstep 33554431 qz60 7 svfb11 (by decide +kernel) fa73)
abbrev fb12 := ((fc8.drop 5).take 1)
abbrev svfb12 : List St := [sx25]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb12 : fb12 = svfb12 := by decide +kernel
abbrev fc12 := uz60 9 svfb12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa75 : vz60 9 ((fc12.drop 0).take 17) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa76 : vz60 9 (fc12.drop 17) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa77 : vz60 9 fc12 := (flink fc12 0 17 fa75 fa76)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa74 : vz60 10 fb12 := shTransfer (p := vz60 10) shfb12 (@fstep 33554431 qz60 7 svfb12 (by decide +kernel) fa77)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa78 : vz60 10 ((fc8.drop 6).take 2) := by decide +kernel
abbrev fb13 := ((fc8.drop 8).take 1)
abbrev svfb13 : List St := [sx26]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb13 : fb13 = svfb13 := by decide +kernel
abbrev fc13 := uz60 9 svfb13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa80 : vz60 9 ((fc13.drop 0).take 15) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa81 : vz60 9 (fc13.drop 15) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa82 : vz60 9 fc13 := (flink fc13 0 15 fa80 fa81)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa79 : vz60 10 fb13 := shTransfer (p := vz60 10) shfb13 (@fstep 33554431 qz60 7 svfb13 (by decide +kernel) fa82)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa83 : vz60 10 ((fc8.drop 9).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa84 : vz60 10 ((fc8.drop 11).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa85 : vz60 10 ((fc8.drop 17).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa86 : vz60 10 ((fc8.drop 18).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa87 : vz60 10 ((fc8.drop 20).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa88 : vz60 10 ((fc8.drop 21).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa89 : vz60 10 ((fc8.drop 22).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa90 : vz60 10 ((fc8.drop 25).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa91 : vz60 10 (fc8.drop 29) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa92 : vz60 10 fc8 := (flink fc8 0 1 fa59 (flink fc8 1 1 fa60 (flink fc8 2 1 fa65 (flink fc8 3 1 fa66 (flink fc8 4 1 fa70 (flink fc8 5 1 fa74 (flink fc8 6 2 fa78 (flink fc8 8 1 fa79 (flink fc8 9 2 fa83 (flink fc8 11 6 fa84 (flink fc8 17 1 fa85 (flink fc8 18 2 fa86 (flink fc8 20 1 fa87 (flink fc8 21 1 fa88 (flink fc8 22 3 fa89 (flink fc8 25 4 fa90 fa91))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa58 : vz60 11 fb8 := shTransfer (p := vz60 11) shfb8 (@fstep 33554431 qz60 8 svfb8 (by decide +kernel) fa92)
abbrev qy163 : List (ℕ × ℕ) := [(7347431,8),(15744015,8),(14694862,8),(15855,7),(11545963,7),(13645229,7),(15729135,7),(15744480,7),(7347207,7),(13644813,7),(7399,6),(7340263,6),(7347424,6),(11545611,6),(13631917,6),(14694414,6),(14694848,6),(3148899,6),(14798,5),(5248165,5),(11534699,5),(14680526,5),(15744000,5),(7175,5),(15375,5),(3148803,5),(3148896,5),(5248005,5),(6297798,5),(10496320,5),(10496330,5),(11545952,5),(12595212,5),(12595596,5),(231,4),(495,4),(5285,4),(6342,4),(11627,4),(13741,4)]
abbrev vy163 := fl 15744495 qy163
abbrev uy163 := fk 15744495 qy163
abbrev sw88 : W := ⟨15,262143,54148955206583811,260604,54148955206842876,maskWord173,0,maskWord173⟩
abbrev sw89 : W := ⟨480,133955584,505390248594782236,126615552,505390248714057756,maskWord174,0,maskWord174⟩
abbrev sw90 : W := ⟨15728640,9223336852482686976,6931066266442727808,2292297025959493632,2292323465879028096,maskWord175,0,maskWord175⟩
abbrev sw91 : W := ⟨1049633,17979214137393663,649787462479005732,16712576742195675,665233401826003419,maskWord176,0,maskWord176⟩
abbrev sw92 : W := ⟨2099266,68585520640,2454752636031799432,50331840000,2454752668109958792,maskWord177,0,maskWord177⟩
abbrev sw93 : W := ⟨4198532,35115786567680,4638760496030679809,17454813675520,4638760289871463169,maskWord178,0,maskWord178⟩
abbrev sx28 : St := ⟨0,(appendWord (appendWord (appendWord 156374987327649 9955316421340858920) 16397087967508193934) 2891739943741556769),[sw88,sw89,sw90,sw91,sw92,sw93]⟩
abbrev sw94 : W := ⟨8397064,9205357638345293824,1480071442313290834,7728176960567771136,7731067725103539282,maskWord180,0,maskWord180⟩
abbrev sx29 : St := ⟨0,(appendWord (appendWord (appendWord 156442616281249 10248119649172620840) 16468019661639295370) 1738536964174776352),[sw88,sw89,sw90,sw91,sw92,sw94]⟩
abbrev sx30 : St := ⟨0,(appendWord (appendWord (appendWord 160771960092898 9955315321556600360) 16397087692631335306) 1756551363741222944),[sw88,sw89,sw90,sw91,sw93,sw94]⟩
abbrev sx31 : St := ⟨0,(appendWord (appendWord (appendWord 156374970546402 9959890372259907113) 2560921333989400970) 1738536964158003232),[sw88,sw89,sw90,sw92,sw93,sw94]⟩
abbrev sx32 : St := ⟨0,(appendWord (appendWord (appendWord 156373896804513 9955315304376731176) 16395961792723444106) 1738536964157999136),[sw88,sw89,sw90,sw91,sw92,sw93,sw94]⟩
abbrev ey163 : List St := [sx28,sx29,sx30,sx31,sx32]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy163 : rootsFor 15744495 9 qy163 (inpA 1019) [] = ey163 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa93 : vy163 9 ((ey163.drop 0).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa94 : vy163 9 ((ey163.drop 1).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa95 : vy163 9 ((ey163.drop 2).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa96 : vy163 9 ((ey163.drop 3).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa97 : vy163 9 (ey163.drop 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa98 : vy163 9 ey163 := (flink ey163 0 1 fa93 (flink ey163 1 1 fa94 (flink ey163 2 1 fa95 (flink ey163 3 1 fa96 fa97))))
abbrev qy164 : List (ℕ × ℕ) := [(15744495,10),(24141559,9),(31488990,9),(32537631,9),(7347431,8),(15744015,8),(14694862,8),(24140823,8),(28340091,8),(32538592,8),(15855,7),(24311,7),(32767,7),(11545963,7),(13645229,7)]
abbrev vy164 := fl 32538623 qy164
abbrev uy164 := fk 32538623 qy164
abbrev sw95 : W := ⟨1050593,0x3ffe0000007ffc001fff,(appendWord 4063728 1117029063674757368),0x3e0e0000007c1c001f07,(appendWord 4079118 1117029580077473543),0,0,0⟩
abbrev sw96 : W := ⟨31,67108863,(appendWord 114702 31529046152110087),67051512,(appendWord 114702 31529046219104248),18014398509481984,0,18014398509481984⟩
abbrev sw97 : W := ⟨32505856,(67108863 * 2^65),((appendWord 114702 31529046152110087) * 2^10),(8381439 * 2^65),((appendWord 16369 18442244322842697735) * 2^10),0x1041000000000000000,0,0x1041000000000000000⟩
abbrev sw98 : W := ⟨2099266,4503049938657280,(appendWord 17041440 4684315428313498640),3931303883694080,(appendWord 17041440 4687674986142229520),(2^84),0,(2^84)⟩
abbrev sw99 : W := ⟨4198532,36888985097480437760,(appendWord 33574914 9229002223667652609),27661109323492229120,(appendWord 33574915 9215491699462121473),0x40000001000000000000,0,0x40000001000000000000⟩
abbrev sw100 : W := ⟨8397064,(8191 * 2^78),(appendWord 4751940 1306203340587417890),(7901 * 2^78),(appendWord 129450564 1306203340587417890),73786980692901494848,0,73786980692901494848⟩
abbrev sx33 : St := ⟨1050593,(appendWord 36217478 2909749875484788768),[sw95,sw96,sw97,sw98,sw99,sw100]⟩
abbrev sw101 : W := ⟨992,549688705024,(appendWord 1966320 540497934036172920),541635641344,(appendWord 1966320 540498467618750584),4399120515072,0,4399120515072⟩
abbrev sw102 : W := ⟨1049633,0x3ffe0000000000001fff,(appendWord 2228496 612564325240995976),0x3eee0000000000001f77,(appendWord 2244334 612564325241003895),68719480832,0,68719480832⟩
abbrev sx34 : St := ⟨0,(appendWord 36217478 2909749875484788768),[sw96,sw101,sw97,sw102,sw98,sw99,sw100]⟩
abbrev ey164 : List St := [sx34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy164 : rootsFor 32538623 10 qy164 (inpA 1019) [] = ey164 := by decide +kernel
abbrev fb14 := ey164
abbrev svfb14 : List St := [sx34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb14 : fb14 = svfb14 := by decide +kernel
abbrev fc14 := uy164 9 svfb14
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa100 : vy164 9 ((fc14.drop 0).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa101 : vy164 9 ((fc14.drop 5).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa102 : vy164 9 ((fc14.drop 9).take 2) := by decide +kernel
abbrev fb15 := ((fc14.drop 11).take 1)
abbrev svfb15 : List St := [sx33]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb15 : fb15 = svfb15 := by decide +kernel
abbrev fc15 := uy164 8 svfb15
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa104 : vy164 8 ((fc15.drop 0).take 24) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa105 : vy164 8 (fc15.drop 24) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa106 : vy164 8 fc15 := (flink fc15 0 24 fa104 fa105)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa103 : vy164 9 fb15 := shTransfer (p := vy164 9) shfb15 (@fstep 32538623 qy164 6 svfb15 (by decide +kernel) fa106)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa107 : vy164 9 ((fc14.drop 12).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa108 : vy164 9 ((fc14.drop 18).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa109 : vy164 9 (fc14.drop 20) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa110 : vy164 9 fc14 := (flink fc14 0 5 fa100 (flink fc14 5 4 fa101 (flink fc14 9 2 fa102 (flink fc14 11 1 fa103 (flink fc14 12 6 fa107 (flink fc14 18 2 fa108 fa109))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa99 : vy164 10 fb14 := shTransfer (p := vy164 10) shfb14 (@fstep 32538623 qy164 7 svfb14 (by decide +kernel) fa110)
abbrev qz62 : List (ℕ × ℕ) := [(16236015,11),(24895223,10),(33553439,10),(24871671,9),(24895200,9),(29224800,9),(32441310,9),(33522656,9),(777975,8),(7576807,9),(16235535,9),(16236000,9),(24894487,8),(29223936,7),(31359904,7)]
abbrev vz62 := fl 33554431 qz62
abbrev uz62 := fk 33554431 qz62
abbrev sw103 : W := ⟨31,1073741823,maskWord158,1073512440,maskWord159,(1170940301163102273 * 2^24),0,(1170940301163102273 * 2^24)⟩
abbrev sw104 : W := ⟨992,35183298347008,maskWord192,35054449328128,maskWord193,0x41001000000000001000,0,0x41001000000000001000⟩
abbrev sw105 : W := ⟨31744,0x7ffffffe00000000000,maskWord130,0x7c7ff8fe00000000000,maskWord131,((appendWord 4 17039361) * 2^18),0,((appendWord 4 17039361) * 2^18)⟩
abbrev sw106 : W := ⟨32505856,(1073741823 * 2^120),maskWord138,(134189055 * 2^120),maskWord140,281474976710656,0,281474976710656⟩
abbrev sw107 : W := ⟨1082401,maskWord141,maskWord142,maskWord143,maskWord144,68719476736,0,68719476736⟩
abbrev sw108 : W := ⟨2164802,maskWord145,maskWord146,maskWord147,maskWord148,(2^84),0,(2^84)⟩
abbrev sw109 : W := ⟨4329604,maskWord149,maskWord150,maskWord151,maskWord152,0x40000000000040000000,0,0x40000000000040000000⟩
abbrev sw110 : W := ⟨8659208,(32767 * 2^135),maskWord162,(31453 * 2^135),maskWord164,0x1000041000001040040,0,0x1000041000001040040⟩
abbrev sx35 : St := ⟨0,(appendWord 35152262 1756828301067946016),[sw103,sw104,sw105,sw106,sw107,sw108,sw109,sw110]⟩
abbrev ez62 : List St := [sx35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz62 : rootsFor 33554431 11 qz62 (inpA 503) [31744,992,31] = ez62 := by decide +kernel
abbrev fb16 := ez62
abbrev svfb16 : List St := [sx35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb16 : fb16 = svfb16 := by decide +kernel
abbrev fc16 := uz62 10 svfb16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa112 : vz62 10 ((fc16.drop 0).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa113 : vz62 10 ((fc16.drop 3).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa114 : vz62 10 ((fc16.drop 4).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa115 : vz62 10 ((fc16.drop 6).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa116 : vz62 10 ((fc16.drop 10).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa117 : vz62 10 (fc16.drop 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa118 : vz62 10 fc16 := (flink fc16 0 3 fa112 (flink fc16 3 1 fa113 (flink fc16 4 2 fa114 (flink fc16 6 4 fa115 (flink fc16 10 3 fa116 fa117)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa111 : vz62 11 fb16 := shTransfer (p := vz62 11) shfb16 (@fstep 33554431 qz62 8 svfb16 (by decide +kernel) fa118)
abbrev qy196 : List (ℕ × ℕ) := [(16235535,10),(33553408,9),(32537631,9),(31388701,9),(29223963,9),(33521695,8),(32471070,8),(24894487,8),(1047583,6)]
abbrev vy196 := fl 33553439 qy196
abbrev uy196 := fk 33553439 qy196
abbrev sw111 : W := ⟨31,4194303,(appendWord 117497884 252324784593975303),4179960,(appendWord 117497884 252324784598140920),64,0,64⟩
abbrev sw112 : W := ⟨31744,17592181850112,(appendWord 939983072 2018598276751802424),17110910631936,(appendWord 939983072 2018614906391216184),1073741824,0,1073741824⟩
abbrev sw113 : W := ⟨1015808,0x1ffffffff00000000000,(appendWord 3222799104 6920908377434751168),0x1cff9ff3f00000000000,(appendWord 3222805759 11525821404235038912),4096,0,4096⟩
abbrev sw114 : W := ⟨1082369,(appendWord 16769024 36011204832921599),(appendWord 134283296 288371182393114632),(appendWord 16703488 35870467344566263),(appendWord 150921248 324100912249325559),68719476736,0,68719476736⟩
abbrev sw115 : W := ⟨2164738,73750947506409175040,((appendWord 16785412 36046397799139329) * 2^8),64527575468480133120,((appendWord 16785412 252078442449729529) * 2^8),262144,0,262144⟩
abbrev sw116 : W := ⟨4329476,0x1ffc00000ffe00000000,(appendWord 8610916357 45057997248924161),0x17f800000bfc00000000,(appendWord 8610920441 45066767572142593),16777216,0,16777216⟩
abbrev sw117 : W := ⟨8658952,(2047 * 2^88),(appendWord 1376403784 2955804619529424978),(1965 * 2^88),(appendWord 32967901512 2955804619529424978),4398046511104,0,4398046511104⟩
abbrev sx36 : St := ⟨0,10280538418055200,[sw111,sw112,sw113,sw114,sw115,sw116,sw117]⟩
abbrev ey196 : List St := [sx36]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shy196 : rootsFor 33553439 10 qy196 (inpA 1007) [] = ey196 := by decide +kernel
abbrev fb17 := ey196
abbrev svfb17 : List St := [sx36]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb17 : fb17 = svfb17 := by decide +kernel
abbrev fc17 := uy196 9 svfb17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa120 : vy196 9 ((fc17.drop 0).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa121 : vy196 9 (fc17.drop 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa122 : vy196 9 fc17 := (flink fc17 0 5 fa120 fa121)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa119 : vy196 10 fb17 := shTransfer (p := vy196 10) shfb17 (@fstep 33553439 qy196 7 svfb17 (by decide +kernel) fa122)
abbrev qz64 : List (ℕ × ℕ) := [(24895223,10),(33553439,10),(24311,7),(24140823,7),(24871648,7),(28339227,7),(29223936,7),(31359904,7),(31388672,7),(7340263,6),(7347424,6),(13631917,6),(14694414,6),(14694848,6),(15138830,6),(15139264,6),(23254,5),(688821,5),(709653,5),(721622,5),(19942419,5),(20564992,5),(23812800,5),(20083,4),(642656,4),(19923571,4),(23789590,4),(22729728,5)]
abbrev vz64 := fl 33554431 qz64
abbrev uz64 := fk 33554431 qz64
abbrev sw118 : W := ⟨1015839,(appendWord 72057594037925888 1073741823),(appendWord (appendWord 394124 511174157503838400) 8178786520061414407),(appendWord 65286594799583232 972846072),(appendWord (appendWord 394124 569689753065078976) 8178786520933364728),0x40001000000000000000,0,0x40001000000000000000⟩
abbrev sw119 : W := ⟨31,1073741823,maskWord158,1073512440,maskWord159,maskWord218,0,maskWord218⟩
abbrev sw120 : W := ⟨992,35183298347008,maskWord192,35054449328128,maskWord193,maskWord219,0,maskWord219⟩
abbrev sw121 : W := ⟨31744,0x7ffffffe00000000000,maskWord130,0x7c7ff8fe00000000000,maskWord131,maskWord220,0,maskWord220⟩
abbrev sw122 : W := ⟨32505856,(1073741823 * 2^120),maskWord138,(134189055 * 2^120),maskWord140,((appendWord (285873023488065 * 2^20) 1) * 2^12),0,((appendWord (285873023488065 * 2^20) 1) * 2^12)⟩
abbrev sw123 : W := ⟨1082401,maskWord141,maskWord142,maskWord143,maskWord144,((appendWord 1048576 1152925902670401601) * 2^72),0,((appendWord 1048576 1152925902670401601) * 2^72)⟩
abbrev sw124 : W := ⟨2164802,maskWord145,maskWord146,maskWord147,maskWord148,maskWord223,0,maskWord223⟩
abbrev sw125 : W := ⟨4329604,maskWord149,maskWord150,maskWord151,maskWord152,((appendWord 73201090492891136 65) * 2^30),0,((appendWord 73201090492891136 65) * 2^30)⟩
abbrev sw126 : W := ⟨8659208,(32767 * 2^135),maskWord162,(31453 * 2^135),maskWord164,maskWord225,0,maskWord225⟩
abbrev sx37 : St := ⟨1015839,(appendWord (appendWord 576479989288 7100532441003614858) 1774561225674725408),[sw118,sw119,sw120,sw121,sw122,sw123,sw124,sw125,sw126]⟩
abbrev sw127 : W := ⟨1016800,((appendWord 67108863 18446708889337495551) * 2^30),(appendWord (appendWord 408588 8653930781001105607) 9335683980050828408),((appendWord 60571448 9111028336775164807) * 2^30),(appendWord (appendWord 408588 8711949382139525319) 9335712308581371000),maskWord231,0,maskWord231⟩
abbrev sx38 : St := ⟨1016800,maskWord232,[sw127,sw118,sw121,sw122,sw123,sw124,sw125,sw126]⟩
abbrev sw128 : W := ⟨1047552,((2^75 - 1) * 2^45),(appendWord (appendWord 507919 9232098027428905208) 139615849186070400),((appendWord 1799 18307128224523481215) * 2^45),(appendWord (appendWord 507919 9286703640318574343) 18307101561626562432),((appendWord 4294967296 4097) * 2^54),0,((appendWord 4294967296 4097) * 2^54)⟩
abbrev sx39 : St := ⟨1047552,maskWord232,[sw128,sw118,sw120,sw122,sw123,sw124,sw125,sw126]⟩
abbrev sw129 : W := ⟨1113121,maskWord154,maskWord155,maskWord156,maskWord157,((appendWord 256 1073741889) * 2^84),0,((appendWord 256 1073741889) * 2^84)⟩
abbrev sw130 : W := ⟨1015808,(35184372088831 * 2^75),maskWord134,(31885736539135 * 2^75),maskWord136,maskWord239,0,maskWord239⟩
abbrev sx40 : St := ⟨1113121,maskWord232,[sw129,sw118,sw130,sw120,sw122,sw124,sw125,sw126]⟩
abbrev sx41 : St := ⟨1015839,maskWord232,[sw118,sw130,sw120,sw121,sw122,sw123,sw124,sw125,sw126]⟩
abbrev sx42 : St := ⟨1015839,(appendWord (appendWord 576475793960 7028474842670702982) 603625321484388384),[sw118,sw119,sw130,sw120,sw121,sw122,sw123,sw124,sw125,sw126]⟩
abbrev sw131 : W := ⟨4329631,(appendWord 72055395014674431 17293857753474793471),(appendWord ((appendWord 2049 14988999937819050013) * 2^9) 8358936002882150407),(appendWord 54025603342403071 9223398417348976632),(appendWord (appendWord 1049504 558429311850266111) 9511875084105310200),((appendWord 17592253153280 1) * 2^36),0,((appendWord 17592253153280 1) * 2^36)⟩
abbrev sx43 : St := ⟨4329631,(appendWord (appendWord 593655663160 7028474847032812170) 2927768602247829536),[sw131,sw125,sw120,sw121,sw130,sw122,sw123,sw124,sw126]⟩
abbrev sw132 : W := ⟨8659231,(appendWord (32767 * 2^71) 1073741823),maskWord127,(appendWord (3931 * 2^74) 1030519512),maskWord129,maskWord247,0,maskWord247⟩
abbrev sx44 : St := ⟨8659231,maskWord248,[sw132,sw120,sw121,sw130,sw122,sw123,sw124,sw125]⟩
abbrev sw133 : W := ⟨32736,0x7ffffffffffc0000000,maskWord249,0x7c07f80ff01c0000000,(appendWord (appendWord 130051 17872517597218457536) 9187623622850380792),maskWord251,0,maskWord251⟩
abbrev sx45 : St := ⟨32736,maskWord252,[sw133,sw121,sw119,sw130,sw122,sw123,sw124,sw125,sw126]⟩
abbrev sx46 : St := ⟨1016800,maskWord232,[sw127,sw130,sw119,sw121,sw122,sw123,sw124,sw125,sw126]⟩
abbrev sw134 : W := ⟨8682760,((appendWord 2198956146688 1073741823) * 2^45),(appendWord (appendWord 250119 11677627256720396410) 2374595370430826402),((appendWord 2067825426432 1009711197) * 2^45),(appendWord (appendWord 3944071 11677627256720398213) 16072117715217745826),maskWord257,0,maskWord257⟩
abbrev sw135 : W := ⟨1083361,(appendWord (1152886320234790911 * 2^11) 35183298379775),(appendWord (appendWord 31744 17870828695817011215) 9232098027428905208),(appendWord (1144160595956760327 * 2^11) 34917010407175),(appendWord (appendWord 31871 504948532742469647) 9232132678151339783),((appendWord 1048576 4097) * 2^72),0,((appendWord 1048576 4097) * 2^72)⟩
abbrev sx47 : St := ⟨8682760,maskWord248,[sw134,sw135,sw119,sw130,sw122,sw124,sw125]⟩
abbrev sx48 : St := ⟨1083361,maskWord248,[sw135,sw119,sw121,sw130,sw122,sw124,sw125,sw126]⟩
abbrev sx49 : St := ⟨1113121,maskWord263,[sw129,sw135,sw119,sw130,sw122,sw124,sw125,sw126]⟩
abbrev sx50 : St := ⟨1083361,maskWord263,[sw135,sw123,sw119,sw121,sw130,sw122,sw124,sw125,sw126]⟩
abbrev sw136 : W := ⟨2165730,((appendWord 67106816 35184372088831) * 2^15),(appendWord (appendWord 539664 8656182649536364807) 9371713876614975608),((appendWord 58472448 30657338404743) * 2^15),(appendWord (appendWord 539664 8656184282630570247) 10227951701701398648),maskWord268,0,maskWord268⟩
abbrev sx51 : St := ⟨2165730,maskWord248,[sw136,sw119,sw121,sw130,sw122,sw123,sw125,sw126]⟩
abbrev sx52 : St := ⟨2165730,(appendWord (appendWord 576480054840 11712200592434176646) 2927482799017826336),[sw136,sw124,sw119,sw121,sw130,sw122,sw123,sw125,sw126]⟩
abbrev sw137 : W := ⟨32641156,((appendWord 72057594037925888 35183298379775) * 2^30),(appendWord ((appendWord 14336 17294350350790656015) * 2^8) 2161793793848832001),((appendWord 4501537980151808 2197949515775) * 2^31),maskWord273,(65 * 2^138),0,(65 * 2^138)⟩
abbrev sw138 : W := ⟨8659944,((appendWord 72055395014672384 32767) * 2^30),(appendWord (appendWord 179461 8794109597320990807) 11578545041168991610),((appendWord 68972364410388480 31365) * 2^30),(appendWord (appendWord 4014725 8794109597320990807) 11578577213695264122),((appendWord (18295873486458881 * 2^26) 1) * 2^18),0,((appendWord (18295873486458881 * 2^26) 1) * 2^18)⟩
abbrev sx53 : St := ⟨32641156,maskWord248,[sw137,sw138,sw119,sw121,sw130,sw123,sw124]⟩
abbrev sx54 : St := ⟨8659944,maskWord248,[sw138,sw119,sw121,sw130,sw122,sw123,sw124,sw125]⟩
abbrev sx55 : St := ⟨1047552,maskWord252,[sw128,sw121,sw119,sw120,sw122,sw123,sw124,sw125,sw126]⟩
abbrev sx56 : St := ⟨1047552,maskWord232,[sw128,sw130,sw119,sw120,sw122,sw123,sw124,sw125,sw126]⟩
abbrev sw139 : W := ⟨1114081,(appendWord (appendWord 127 18374686479738732543) 18446744072635842559),maskWord249,(appendWord (appendWord 124 504403158330523584) 9187623622817119239),(appendWord (appendWord 130172 506637434140770240) 9187623622850411527),maskWord251,0,maskWord251⟩
abbrev sx57 : St := ⟨1114081,(appendWord (appendWord 593391488568 11711092559523127946) 2927768672041048096),[sw139,sw129,sw119,sw130,sw122,sw124,sw125,sw126]⟩
abbrev sx58 : St := ⟨8659944,maskWord248,[sw138,sw129,sw119,sw130,sw122,sw124,sw125]⟩
abbrev sx59 : St := ⟨1113121,maskWord248,[sw129,sw119,sw120,sw130,sw122,sw124,sw125,sw126]⟩
abbrev sx60 : St := ⟨1113121,maskWord252,[sw129,sw121,sw119,sw120,sw130,sw122,sw124,sw125,sw126]⟩
abbrev sx61 : St := ⟨1113121,maskWord263,[sw129,sw123,sw119,sw120,sw130,sw122,sw124,sw125,sw126]⟩
abbrev sx62 : St := ⟨8682760,maskWord248,[sw134,sw119,sw120,sw130,sw122,sw123,sw124,sw125]⟩
abbrev sw140 : W := ⟨9412872,((appendWord 2047 17293857753474793471) * 2^75),(appendWord (appendWord 430349 2457351539101602002) 2424136478206528802),((appendWord 1837 14988011134230917853) * 2^75),(appendWord (appendWord 3763853 2514622449515423954) 2424136478206528802),maskWord287,0,maskWord287⟩
abbrev sx63 : St := ⟨9412872,maskWord248,[sw140,sw119,sw120,sw121,sw122,sw123,sw124,sw125]⟩
abbrev sw141 : W := ⟨32573506,((appendWord (1152921503533137919 * 2^11) 35183298379775) * 2^15),(appendWord (appendWord 3672176 1216009009039968001) 1009400070929936400),((appendWord (143521433543249903 * 2^11) 4379792904175) * 2^15),(appendWord (appendWord 522127 17284850828015863553) 143547857389482000),(65 * 2^102),0,(65 * 2^102)⟩
abbrev sx64 : St := ⟨32573506,maskWord248,[sw141,sw119,sw120,sw121,sw130,sw123,sw125,sw126]⟩
abbrev sw142 : W := ⟨913275,(appendWord 2199023253504 1152886321308499967),(appendWord (appendWord 524047 18311631961593999615) 16284950279860719614),(appendWord 1924271179776 1008841501842665473),maskWord273,0,(65 * 2^138),(65 * 2^138)⟩
abbrev sx65 : St := ⟨913275,(appendWord (appendWord 593659857464 11712218459498128010) 2927768672041048096),[sw142,sw119,sw120,sw121,sw130,sw123,sw124,sw126]⟩
abbrev sx66 : St := ⟨32641156,maskWord248,[sw137,sw119,sw120,sw121,sw130,sw123,sw124,sw126]⟩
abbrev sw143 : W := ⟨3247203,(appendWord (1152886321308499967 * 2^11) 1152886321308499967),(appendWord (appendWord 543760 10962096029641785609) 9372839810882605208),(appendWord (1003423108535938919 * 2^11) 1003423108535938919),(appendWord (appendWord 543855 7431275550632261897) 10226799706645983079),0,0,0⟩
abbrev sx67 : St := ⟨3247203,(appendWord (appendWord 576211619368 11711074688164192646) 2927482799017826336),[sw143,sw123,sw124,sw119,sw120,sw121,sw130,sw122,sw125,sw126]⟩
abbrev sw144 : W := ⟨9741609,(appendWord ((appendWord 2047 18446708889337495551) * 2^11) 32767),(appendWord (appendWord 185605 12252979667479122010) 11580233942570436010),(appendWord ((appendWord 1957 6866476503740217941) * 2^11) 31317),(appendWord (appendWord 4008698 6128084174316415066) 11580233942570465877),(1152921573326585857 * 2^96),0,(1152921573326585857 * 2^96)⟩
abbrev sx68 : St := ⟨9741609,maskWord263,[sw144,sw123,sw119,sw120,sw121,sw130,sw122,sw124,sw125]⟩
abbrev sx69 : St := ⟨0,maskWord248,[sw119,sw120,sw121,sw130,sw122,sw123,sw124,sw125,sw126]⟩
abbrev ez64 : List St := [sx69]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shz64 : rootsFor 33554431 11 qz64 (inpA 511) [32505856,1015808,31744,992,31] = ez64 := by decide +kernel
abbrev fb18 := ez64
abbrev svfb18 : List St := [sx69]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb18 : fb18 = svfb18 := by decide +kernel
abbrev fc18 := uz64 10 svfb18
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa124 : vz64 10 ((fc18.drop 0).take 3) := by decide +kernel
abbrev fb19 := ((fc18.drop 3).take 1)
abbrev svfb19 : List St := [sx37]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb19 : fb19 = svfb19 := by decide +kernel
abbrev fc19 := uz64 9 svfb19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa126 : vz64 9 ((fc19.drop 0).take 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa127 : vz64 9 (fc19.drop 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa128 : vz64 9 fc19 := (flink fc19 0 13 fa126 fa127)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa125 : vz64 10 fb19 := shTransfer (p := vz64 10) shfb19 (@fstep 33554431 qz64 7 svfb19 (by decide +kernel) fa128)
abbrev fb20 := ((fc18.drop 4).take 1)
abbrev svfb20 : List St := [sx41]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb20 : fb20 = svfb20 := by decide +kernel
abbrev fc20 := uz64 9 svfb20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa130 : vz64 9 ((fc20.drop 0).take 6) := by decide +kernel
abbrev fb21 := ((fc20.drop 6).take 1)
abbrev svfb21 : List St := [sx38]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb21 : fb21 = svfb21 := by decide +kernel
abbrev fc21 := uz64 8 svfb21
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa132 : vz64 8 ((fc21.drop 0).take 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa133 : vz64 8 (fc21.drop 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa134 : vz64 8 fc21 := (flink fc21 0 12 fa132 fa133)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa131 : vz64 9 fb21 := shTransfer (p := vz64 9) shfb21 (@fstep 33554431 qz64 6 svfb21 (by decide +kernel) fa134)
abbrev fb22 := ((fc20.drop 7).take 1)
abbrev svfb22 : List St := [sx39]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb22 : fb22 = svfb22 := by decide +kernel
abbrev fc22 := uz64 8 svfb22
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa136 : vz64 8 ((fc22.drop 0).take 18) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa137 : vz64 8 (fc22.drop 18) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa138 : vz64 8 fc22 := (flink fc22 0 18 fa136 fa137)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa135 : vz64 9 fb22 := shTransfer (p := vz64 9) shfb22 (@fstep 33554431 qz64 6 svfb22 (by decide +kernel) fa138)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa139 : vz64 9 ((fc20.drop 8).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa140 : vz64 9 ((fc20.drop 12).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa141 : vz64 9 ((fc20.drop 13).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa142 : vz64 9 ((fc20.drop 14).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa143 : vz64 9 ((fc20.drop 17).take 1) := by decide +kernel
abbrev fb23 := ((fc20.drop 18).take 1)
abbrev svfb23 : List St := [sx40]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb23 : fb23 = svfb23 := by decide +kernel
abbrev fc23 := uz64 8 svfb23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa145 : vz64 8 ((fc23.drop 0).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa146 : vz64 8 (fc23.drop 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa147 : vz64 8 fc23 := (flink fc23 0 10 fa145 fa146)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa144 : vz64 9 fb23 := shTransfer (p := vz64 9) shfb23 (@fstep 33554431 qz64 6 svfb23 (by decide +kernel) fa147)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa148 : vz64 9 ((fc20.drop 19).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa149 : vz64 9 ((fc20.drop 23).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa150 : vz64 9 (fc20.drop 30) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa151 : vz64 9 fc20 := (flink fc20 0 6 fa130 (flink fc20 6 1 fa131 (flink fc20 7 1 fa135 (flink fc20 8 4 fa139 (flink fc20 12 1 fa140 (flink fc20 13 1 fa141 (flink fc20 14 3 fa142 (flink fc20 17 1 fa143 (flink fc20 18 1 fa144 (flink fc20 19 4 fa148 (flink fc20 23 7 fa149 fa150)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa129 : vz64 10 fb20 := shTransfer (p := vz64 10) shfb20 (@fstep 33554431 qz64 7 svfb20 (by decide +kernel) fa151)
abbrev fb24 := ((fc18.drop 5).take 1)
abbrev svfb24 : List St := [sx42]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb24 : fb24 = svfb24 := by decide +kernel
abbrev fc24 := uz64 9 svfb24
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa153 : vz64 9 ((fc24.drop 0).take 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa154 : vz64 9 (fc24.drop 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa155 : vz64 9 fc24 := (flink fc24 0 11 fa153 fa154)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa152 : vz64 10 fb24 := shTransfer (p := vz64 10) shfb24 (@fstep 33554431 qz64 7 svfb24 (by decide +kernel) fa155)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa156 : vz64 10 ((fc18.drop 6).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa157 : vz64 10 ((fc18.drop 11).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa158 : vz64 10 ((fc18.drop 13).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa159 : vz64 10 ((fc18.drop 15).take 1) := by decide +kernel
abbrev fb25 := ((fc18.drop 16).take 1)
abbrev svfb25 : List St := [sx43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb25 : fb25 = svfb25 := by decide +kernel
abbrev fc25 := uz64 9 svfb25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa161 : vz64 9 ((fc25.drop 0).take 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa162 : vz64 9 (fc25.drop 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa163 : vz64 9 fc25 := (flink fc25 0 11 fa161 fa162)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa160 : vz64 10 fb25 := shTransfer (p := vz64 10) shfb25 (@fstep 33554431 qz64 7 svfb25 (by decide +kernel) fa163)
abbrev fb26 := ((fc18.drop 17).take 1)
abbrev svfb26 : List St := [sx44]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb26 : fb26 = svfb26 := by decide +kernel
abbrev fc26 := uz64 9 svfb26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa165 : vz64 9 ((fc26.drop 0).take 27) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa166 : vz64 9 (fc26.drop 27) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa167 : vz64 9 fc26 := (flink fc26 0 27 fa165 fa166)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa164 : vz64 10 fb26 := shTransfer (p := vz64 10) shfb26 (@fstep 33554431 qz64 7 svfb26 (by decide +kernel) fa167)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa168 : vz64 10 ((fc18.drop 18).take 1) := by decide +kernel
abbrev fb27 := ((fc18.drop 19).take 1)
abbrev svfb27 : List St := [sx45]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb27 : fb27 = svfb27 := by decide +kernel
abbrev fc27 := uz64 9 svfb27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa170 : vz64 9 ((fc27.drop 0).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa171 : vz64 9 ((fc27.drop 6).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa172 : vz64 9 ((fc27.drop 15).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa173 : vz64 9 ((fc27.drop 17).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa174 : vz64 9 ((fc27.drop 21).take 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa175 : vz64 9 (fc27.drop 32) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa176 : vz64 9 fc27 := (flink fc27 0 6 fa170 (flink fc27 6 9 fa171 (flink fc27 15 2 fa172 (flink fc27 17 4 fa173 (flink fc27 21 11 fa174 fa175)))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa169 : vz64 10 fb27 := shTransfer (p := vz64 10) shfb27 (@fstep 33554431 qz64 7 svfb27 (by decide +kernel) fa176)
abbrev fb28 := ((fc18.drop 20).take 1)
abbrev svfb28 : List St := [sx46]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb28 : fb28 = svfb28 := by decide +kernel
abbrev fc28 := uz64 9 svfb28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa178 : vz64 9 ((fc28.drop 0).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa179 : vz64 9 ((fc28.drop 5).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa180 : vz64 9 ((fc28.drop 14).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa181 : vz64 9 (fc28.drop 16) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa182 : vz64 9 fc28 := (flink fc28 0 5 fa178 (flink fc28 5 9 fa179 (flink fc28 14 2 fa180 fa181)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa177 : vz64 10 fb28 := shTransfer (p := vz64 10) shfb28 (@fstep 33554431 qz64 7 svfb28 (by decide +kernel) fa182)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa183 : vz64 10 ((fc18.drop 21).take 1) := by decide +kernel
abbrev fb29 := ((fc18.drop 22).take 1)
abbrev svfb29 : List St := [sx48]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb29 : fb29 = svfb29 := by decide +kernel
abbrev fc29 := uz64 9 svfb29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa185 : vz64 9 ((fc29.drop 0).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa186 : vz64 9 ((fc29.drop 5).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa187 : vz64 9 ((fc29.drop 15).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa188 : vz64 9 ((fc29.drop 20).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa189 : vz64 9 ((fc29.drop 23).take 7) := by decide +kernel
abbrev fb30 := ((fc29.drop 30).take 1)
abbrev svfb30 : List St := [sx47]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb30 : fb30 = svfb30 := by decide +kernel
abbrev fc30 := uz64 8 svfb30
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa191 : vz64 8 ((fc30.drop 0).take 26) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa192 : vz64 8 (fc30.drop 26) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa193 : vz64 8 fc30 := (flink fc30 0 26 fa191 fa192)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa190 : vz64 9 fb30 := shTransfer (p := vz64 9) shfb30 (@fstep 33554431 qz64 6 svfb30 (by decide +kernel) fa193)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa194 : vz64 9 ((fc29.drop 31).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa195 : vz64 9 ((fc29.drop 41).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa196 : vz64 9 (fc29.drop 50) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa197 : vz64 9 fc29 := (flink fc29 0 5 fa185 (flink fc29 5 10 fa186 (flink fc29 15 5 fa187 (flink fc29 20 3 fa188 (flink fc29 23 7 fa189 (flink fc29 30 1 fa190 (flink fc29 31 10 fa194 (flink fc29 41 9 fa195 fa196))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa184 : vz64 10 fb29 := shTransfer (p := vz64 10) shfb29 (@fstep 33554431 qz64 7 svfb29 (by decide +kernel) fa197)
abbrev fb31 := ((fc18.drop 23).take 1)
abbrev svfb31 : List St := [sx50]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb31 : fb31 = svfb31 := by decide +kernel
abbrev fc31 := uz64 9 svfb31
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa199 : vz64 9 ((fc31.drop 0).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa200 : vz64 9 ((fc31.drop 10).take 2) := by decide +kernel
abbrev fb32 := ((fc31.drop 12).take 1)
abbrev svfb32 : List St := [sx49]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb32 : fb32 = svfb32 := by decide +kernel
abbrev fc32 := uz64 8 svfb32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa202 : vz64 8 ((fc32.drop 0).take 18) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa203 : vz64 8 (fc32.drop 18) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa204 : vz64 8 fc32 := (flink fc32 0 18 fa202 fa203)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa201 : vz64 9 fb32 := shTransfer (p := vz64 9) shfb32 (@fstep 33554431 qz64 6 svfb32 (by decide +kernel) fa204)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa205 : vz64 9 ((fc31.drop 13).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa206 : vz64 9 ((fc31.drop 19).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa207 : vz64 9 ((fc31.drop 24).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa208 : vz64 9 ((fc31.drop 28).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa209 : vz64 9 ((fc31.drop 33).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa210 : vz64 9 ((fc31.drop 36).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa211 : vz64 9 (fc31.drop 42) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa212 : vz64 9 fc31 := (flink fc31 0 10 fa199 (flink fc31 10 2 fa200 (flink fc31 12 1 fa201 (flink fc31 13 6 fa205 (flink fc31 19 5 fa206 (flink fc31 24 4 fa207 (flink fc31 28 5 fa208 (flink fc31 33 3 fa209 (flink fc31 36 6 fa210 fa211)))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa198 : vz64 10 fb31 := shTransfer (p := vz64 10) shfb31 (@fstep 33554431 qz64 7 svfb31 (by decide +kernel) fa212)
abbrev fb33 := ((fc18.drop 24).take 1)
abbrev svfb33 : List St := [sx51]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb33 : fb33 = svfb33 := by decide +kernel
abbrev fc33 := uz64 9 svfb33
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa214 : vz64 9 ((fc33.drop 0).take 16) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa215 : vz64 9 (fc33.drop 16) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa216 : vz64 9 fc33 := (flink fc33 0 16 fa214 fa215)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa213 : vz64 10 fb33 := shTransfer (p := vz64 10) shfb33 (@fstep 33554431 qz64 7 svfb33 (by decide +kernel) fa216)
abbrev fb34 := ((fc18.drop 25).take 1)
abbrev svfb34 : List St := [sx52]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb34 : fb34 = svfb34 := by decide +kernel
abbrev fc34 := uz64 9 svfb34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa218 : vz64 9 ((fc34.drop 0).take 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa219 : vz64 9 (fc34.drop 12) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa220 : vz64 9 fc34 := (flink fc34 0 12 fa218 fa219)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa217 : vz64 10 fb34 := shTransfer (p := vz64 10) shfb34 (@fstep 33554431 qz64 7 svfb34 (by decide +kernel) fa220)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa221 : vz64 10 ((fc18.drop 26).take 1) := by decide +kernel
abbrev fb35 := ((fc18.drop 27).take 1)
abbrev svfb35 : List St := [sx54]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb35 : fb35 = svfb35 := by decide +kernel
abbrev fc35 := uz64 9 svfb35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa223 : vz64 9 ((fc35.drop 0).take 11) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa224 : vz64 9 ((fc35.drop 11).take 20) := by decide +kernel
abbrev fb36 := ((fc35.drop 31).take 1)
abbrev svfb36 : List St := [sx53]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb36 : fb36 = svfb36 := by decide +kernel
abbrev fc36 := uz64 8 svfb36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa226 : vz64 8 ((fc36.drop 0).take 17) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa227 : vz64 8 (fc36.drop 17) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa228 : vz64 8 fc36 := (flink fc36 0 17 fa226 fa227)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa225 : vz64 9 fb36 := shTransfer (p := vz64 9) shfb36 (@fstep 33554431 qz64 6 svfb36 (by decide +kernel) fa228)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa229 : vz64 9 (fc35.drop 32) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa230 : vz64 9 fc35 := (flink fc35 0 11 fa223 (flink fc35 11 20 fa224 (flink fc35 31 1 fa225 fa229)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa222 : vz64 10 fb35 := shTransfer (p := vz64 10) shfb35 (@fstep 33554431 qz64 7 svfb35 (by decide +kernel) fa230)
abbrev fb37 := ((fc18.drop 28).take 1)
abbrev svfb37 : List St := [sx55]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb37 : fb37 = svfb37 := by decide +kernel
abbrev fc37 := uz64 9 svfb37
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa232 : vz64 9 ((fc37.drop 0).take 22) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa233 : vz64 9 (fc37.drop 22) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa234 : vz64 9 fc37 := (flink fc37 0 22 fa232 fa233)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa231 : vz64 10 fb37 := shTransfer (p := vz64 10) shfb37 (@fstep 33554431 qz64 7 svfb37 (by decide +kernel) fa234)
abbrev fb38 := ((fc18.drop 29).take 1)
abbrev svfb38 : List St := [sx56]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb38 : fb38 = svfb38 := by decide +kernel
abbrev fc38 := uz64 9 svfb38
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa236 : vz64 9 ((fc38.drop 0).take 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa237 : vz64 9 ((fc38.drop 13).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa238 : vz64 9 (fc38.drop 18) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa239 : vz64 9 fc38 := (flink fc38 0 13 fa236 (flink fc38 13 5 fa237 fa238))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa235 : vz64 10 fb38 := shTransfer (p := vz64 10) shfb38 (@fstep 33554431 qz64 7 svfb38 (by decide +kernel) fa239)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa240 : vz64 10 ((fc18.drop 30).take 5) := by decide +kernel
abbrev fb39 := ((fc18.drop 35).take 1)
abbrev svfb39 : List St := [sx59]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb39 : fb39 = svfb39 := by decide +kernel
abbrev fc39 := uz64 9 svfb39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa242 : vz64 9 ((fc39.drop 0).take 2) := by decide +kernel
abbrev fb40 := ((fc39.drop 2).take 1)
abbrev svfb40 : List St := [sx57]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb40 : fb40 = svfb40 := by decide +kernel
abbrev fc40 := uz64 8 svfb40
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa244 : vz64 8 ((fc40.drop 0).take 15) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa245 : vz64 8 ((fc40.drop 15).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa246 : vz64 8 (fc40.drop 24) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa247 : vz64 8 fc40 := (flink fc40 0 15 fa244 (flink fc40 15 9 fa245 fa246))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa243 : vz64 9 fb40 := shTransfer (p := vz64 9) shfb40 (@fstep 33554431 qz64 6 svfb40 (by decide +kernel) fa247)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa248 : vz64 9 ((fc39.drop 3).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa249 : vz64 9 ((fc39.drop 8).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa250 : vz64 9 ((fc39.drop 11).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa251 : vz64 9 ((fc39.drop 16).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa252 : vz64 9 ((fc39.drop 18).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa253 : vz64 9 ((fc39.drop 21).take 2) := by decide +kernel
abbrev fb41 := ((fc39.drop 23).take 1)
abbrev svfb41 : List St := [sx58]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb41 : fb41 = svfb41 := by decide +kernel
abbrev fc41 := uz64 8 svfb41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa255 : vz64 8 ((fc41.drop 0).take 23) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa256 : vz64 8 (fc41.drop 23) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa257 : vz64 8 fc41 := (flink fc41 0 23 fa255 fa256)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa254 : vz64 9 fb41 := shTransfer (p := vz64 9) shfb41 (@fstep 33554431 qz64 6 svfb41 (by decide +kernel) fa257)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa258 : vz64 9 ((fc39.drop 24).take 7) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa259 : vz64 9 ((fc39.drop 31).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa260 : vz64 9 (fc39.drop 40) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa261 : vz64 9 fc39 := (flink fc39 0 2 fa242 (flink fc39 2 1 fa243 (flink fc39 3 5 fa248 (flink fc39 8 3 fa249 (flink fc39 11 5 fa250 (flink fc39 16 2 fa251 (flink fc39 18 3 fa252 (flink fc39 21 2 fa253 (flink fc39 23 1 fa254 (flink fc39 24 7 fa258 (flink fc39 31 9 fa259 fa260)))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa241 : vz64 10 fb39 := shTransfer (p := vz64 10) shfb39 (@fstep 33554431 qz64 7 svfb39 (by decide +kernel) fa261)
abbrev fb42 := ((fc18.drop 36).take 1)
abbrev svfb42 : List St := [sx60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb42 : fb42 = svfb42 := by decide +kernel
abbrev fc42 := uz64 9 svfb42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa263 : vz64 9 ((fc42.drop 0).take 10) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa264 : vz64 9 ((fc42.drop 10).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa265 : vz64 9 (fc42.drop 16) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa266 : vz64 9 fc42 := (flink fc42 0 10 fa263 (flink fc42 10 6 fa264 fa265))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa262 : vz64 10 fb42 := shTransfer (p := vz64 10) shfb42 (@fstep 33554431 qz64 7 svfb42 (by decide +kernel) fa266)
abbrev fb43 := ((fc18.drop 37).take 1)
abbrev svfb43 : List St := [sx61]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb43 : fb43 = svfb43 := by decide +kernel
abbrev fc43 := uz64 9 svfb43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa268 : vz64 9 ((fc43.drop 0).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa269 : vz64 9 ((fc43.drop 8).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa270 : vz64 9 ((fc43.drop 14).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa271 : vz64 9 ((fc43.drop 19).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa272 : vz64 9 ((fc43.drop 24).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa273 : vz64 9 ((fc43.drop 26).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa274 : vz64 9 (fc43.drop 28) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa275 : vz64 9 fc43 := (flink fc43 0 8 fa268 (flink fc43 8 6 fa269 (flink fc43 14 5 fa270 (flink fc43 19 5 fa271 (flink fc43 24 2 fa272 (flink fc43 26 2 fa273 fa274))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa267 : vz64 10 fb43 := shTransfer (p := vz64 10) shfb43 (@fstep 33554431 qz64 7 svfb43 (by decide +kernel) fa275)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa276 : vz64 10 ((fc18.drop 38).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa277 : vz64 10 ((fc18.drop 39).take 3) := by decide +kernel
abbrev fb44 := ((fc18.drop 42).take 1)
abbrev svfb44 : List St := [sx62]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb44 : fb44 = svfb44 := by decide +kernel
abbrev fc44 := uz64 9 svfb44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa279 : vz64 9 ((fc44.drop 0).take 6) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa280 : vz64 9 ((fc44.drop 6).take 17) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa281 : vz64 9 ((fc44.drop 23).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa282 : vz64 9 ((fc44.drop 27).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa283 : vz64 9 (fc44.drop 35) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa284 : vz64 9 fc44 := (flink fc44 0 6 fa279 (flink fc44 6 17 fa280 (flink fc44 23 4 fa281 (flink fc44 27 8 fa282 fa283))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa278 : vz64 10 fb44 := shTransfer (p := vz64 10) shfb44 (@fstep 33554431 qz64 7 svfb44 (by decide +kernel) fa284)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa285 : vz64 10 ((fc18.drop 43).take 4) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa286 : vz64 10 ((fc18.drop 47).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa287 : vz64 10 ((fc18.drop 48).take 2) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa288 : vz64 10 ((fc18.drop 50).take 2) := by decide +kernel
abbrev fb45 := ((fc18.drop 52).take 1)
abbrev svfb45 : List St := [sx63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb45 : fb45 = svfb45 := by decide +kernel
abbrev fc45 := uz64 9 svfb45
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa290 : vz64 9 ((fc45.drop 0).take 3) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa291 : vz64 9 ((fc45.drop 3).take 5) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa292 : vz64 9 ((fc45.drop 8).take 19) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa293 : vz64 9 (fc45.drop 27) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa294 : vz64 9 fc45 := (flink fc45 0 3 fa290 (flink fc45 3 5 fa291 (flink fc45 8 19 fa292 fa293)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa289 : vz64 10 fb45 := shTransfer (p := vz64 10) shfb45 (@fstep 33554431 qz64 7 svfb45 (by decide +kernel) fa294)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa295 : vz64 10 ((fc18.drop 53).take 4) := by decide +kernel
abbrev fb46 := ((fc18.drop 57).take 1)
abbrev svfb46 : List St := [sx64]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb46 : fb46 = svfb46 := by decide +kernel
abbrev fc46 := uz64 9 svfb46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa297 : vz64 9 ((fc46.drop 0).take 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa298 : vz64 9 (fc46.drop 13) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa299 : vz64 9 fc46 := (flink fc46 0 13 fa297 fa298)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa296 : vz64 10 fb46 := shTransfer (p := vz64 10) shfb46 (@fstep 33554431 qz64 7 svfb46 (by decide +kernel) fa299)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa300 : vz64 10 ((fc18.drop 58).take 3) := by decide +kernel
abbrev fb47 := ((fc18.drop 61).take 1)
abbrev svfb47 : List St := [sx66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb47 : fb47 = svfb47 := by decide +kernel
abbrev fc47 := uz64 9 svfb47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa302 : vz64 9 ((fc47.drop 0).take 14) := by decide +kernel
abbrev fb48 := ((fc47.drop 14).take 1)
abbrev svfb48 : List St := [sx65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb48 : fb48 = svfb48 := by decide +kernel
abbrev fc48 := uz64 8 svfb48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa304 : vz64 8 ((fc48.drop 0).take 18) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa305 : vz64 8 (fc48.drop 18) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa306 : vz64 8 fc48 := (flink fc48 0 18 fa304 fa305)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa303 : vz64 9 fb48 := shTransfer (p := vz64 9) shfb48 (@fstep 33554431 qz64 6 svfb48 (by decide +kernel) fa306)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa307 : vz64 9 (fc47.drop 15) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa308 : vz64 9 fc47 := (flink fc47 0 14 fa302 (flink fc47 14 1 fa303 fa307))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa301 : vz64 10 fb47 := shTransfer (p := vz64 10) shfb47 (@fstep 33554431 qz64 7 svfb47 (by decide +kernel) fa308)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa309 : vz64 10 ((fc18.drop 62).take 5) := by decide +kernel
abbrev fb49 := ((fc18.drop 67).take 1)
abbrev svfb49 : List St := [sx67]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb49 : fb49 = svfb49 := by decide +kernel
abbrev fc49 := uz64 9 svfb49
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa311 : vz64 9 ((fc49.drop 0).take 18) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa312 : vz64 9 (fc49.drop 18) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa313 : vz64 9 fc49 := (flink fc49 0 18 fa311 fa312)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa310 : vz64 10 fb49 := shTransfer (p := vz64 10) shfb49 (@fstep 33554431 qz64 7 svfb49 (by decide +kernel) fa313)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa314 : vz64 10 ((fc18.drop 68).take 3) := by decide +kernel
abbrev fb50 := ((fc18.drop 71).take 1)
abbrev svfb50 : List St := [sx68]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma shfb50 : fb50 = svfb50 := by decide +kernel
abbrev fc50 := uz64 9 svfb50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa316 : vz64 9 ((fc50.drop 0).take 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa317 : vz64 9 (fc50.drop 9) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa318 : vz64 9 fc50 := (flink fc50 0 9 fa316 fa317)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa315 : vz64 10 fb50 := shTransfer (p := vz64 10) shfb50 (@fstep 33554431 qz64 7 svfb50 (by decide +kernel) fa318)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa319 : vz64 10 ((fc18.drop 72).take 8) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa320 : vz64 10 ((fc18.drop 80).take 1) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa321 : vz64 10 (fc18.drop 81) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa322 : vz64 10 fc18 := (flink fc18 0 3 fa124 (flink fc18 3 1 fa125 (flink fc18 4 1 fa129 (flink fc18 5 1 fa152 (flink fc18 6 5 fa156 (flink fc18 11 2 fa157 (flink fc18 13 2 fa158 (flink fc18 15 1 fa159 (flink fc18 16 1 fa160 (flink fc18 17 1 fa164 (flink fc18 18 1 fa168 (flink fc18 19 1 fa169 (flink fc18 20 1 fa177 (flink fc18 21 1 fa183 (flink fc18 22 1 fa184 (flink fc18 23 1 fa198 (flink fc18 24 1 fa213 (flink fc18 25 1 fa217 (flink fc18 26 1 fa221 (flink fc18 27 1 fa222 (flink fc18 28 1 fa231 (flink fc18 29 1 fa235 (flink fc18 30 5 fa240 (flink fc18 35 1 fa241 (flink fc18 36 1 fa262 (flink fc18 37 1 fa267 (flink fc18 38 1 fa276 (flink fc18 39 3 fa277 (flink fc18 42 1 fa278 (flink fc18 43 4 fa285 (flink fc18 47 1 fa286 (flink fc18 48 2 fa287 (flink fc18 50 2 fa288 (flink fc18 52 1 fa289 (flink fc18 53 4 fa295 (flink fc18 57 1 fa296 (flink fc18 58 3 fa300 (flink fc18 61 1 fa301 (flink fc18 62 5 fa309 (flink fc18 67 1 fa310 (flink fc18 68 3 fa314 (flink fc18 71 1 fa315 (flink fc18 72 8 fa319 (flink fc18 80 1 fa320 fa321))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma fa123 : vz64 11 fb18 := shTransfer (p := vz64 11) shfb18 (@fstep 33554431 qz64 8 svfb18 (by decide +kernel) fa322)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y0 : X 11545611 990 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y47 : X 7399 955 6 := moveCond 18649 18130 true y0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y10 : X 5285 1022 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y93 : X 10496010 1007 4 := moveCond 18596 18139 false y10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y185 : X 11545611 1007 6 := xx (cc y93 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y46 : X 7347207 955 6 := moveCond 18184 18121 false y185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y48 : X 7347431 955 8 := xx (cc y47 (cc y46 (uu ub_7340263_5 (uu ub_7347424_5 ee)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y2 : X 15744015 990 8 := moveCond 18649 18706 true y48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z0 : E 16236015 990 10 [] := zz (cc y2 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y5 : X 15744015 958 8 := moveCond 18576 18596 true y48 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z1 : E 16236015 958 10 [1082401] := zz (cc y5 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y43 : X 3148803 987 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y85 : X 3247104 943 4 := moveCond 18203 18057 false y43 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y6 : X 5285 894 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y84 : X 10823680 943 4 := moveCond 18644 18139 false y6 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y86 : X 11906048 943 7 := xx (cc y85 (cc y84 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y8 : X 7399 894 7 := moveCond 18659 18130 true y86 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z2 : E 16236015 894 10 [2164802,1082401] := zz (cc y8 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y9 : X 14680526 766 7 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z3 : E 16236015 766 10 [4329604,2164802,1082401] := zz (cc y9 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y183 : X 11906048 1007 6 := moveCond 18075 18056 false y185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y184 : X 29223936 1007 7 := xx (cc y183 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y16 : X 15855 1022 7 := moveCond 18723 18705 false y184 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y15 : X 7399 1022 6 := moveCond 18650 18129 false y185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y14 : X 6297798 1022 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y13 : X 11534699 1022 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y12 : X 14680526 1022 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y11 : X 495 1022 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y17 : X 15744495 1022 9 := xx (uu ub_7347431_7 (uu ub_15744015_7 (cc y16 (uu ub_11545963_6 (uu ub_13645229_6 (uu ub_14694862_6 (uu ub_15729135_6 (uu ub_15744480_6 (cc y15 (uu ub_7340263_5 (uu ub_7347207_5 (uu ub_7347424_5 (uu ub_11545611_5 (uu ub_13631917_5 (uu ub_13644813_5 (uu ub_14694414_5 (uu ub_14694848_5 (cc y14 (cc y13 (cc y12 (uu ub_14798_4 (uu ub_5248165_4 (uu ub_15744000_4 (cc y11 (cc y10 ee))))))))))))))))))))))))) (@fdone 15744495 9 1022 [] qy17 (by decide +kernel) (shTransfer (p := vy17 9) shy17 fa5))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z4 : E 16236015 1022 10 [8659208,4329604,2164802,1082401] := zz (cc y17 ee) (by decide +kernel)
lemma z5 : E 16236015 1022 10 [4329604,2164802,1082401] := rootFree_split 8659208 (by decide) z3 z4
lemma z6 : E 16236015 1022 10 [2164802,1082401] := rootFree_split 4329604 (by decide) z2 z5
lemma z7 : E 16236015 1022 10 [1082401] := rootFree_split 2164802 (by decide) z1 z6
lemma z8 : E 16236015 1022 10 [] := rootFree_split 1082401 (by decide) z0 z7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y41 : X 7340263 1021 6 := xx (uu ub_231_3 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y121 : X 14694414 767 6 := moveCond 18649 18706 true y41 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y120 : X 14694848 767 6 := moveCond 18586 18698 true y41 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y119 : X 14680526 767 5 := moveCond 18635 18594 true y12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y34 : X 15729120 1021 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y118 : X 10496330 767 4 := moveCond 18584 18696 true y34 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y117 : X 12595596 767 4 := moveCond 18648 18697 true y34 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y35 : X 12583308 1021 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y116 : X 14680078 767 4 := moveCond 18586 18705 true y35 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y115 : X 14680512 767 4 := moveCond 18649 18704 true y35 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y114 : X 14694400 767 4 := moveCond 18059 18596 true y10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y27 : X 12583296 1021 3 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y113 : X 10485770 767 3 := moveCond 18584 18705 true y27 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y26 : X 14680512 1021 3 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y112 : X 10486090 767 3 := moveCond 18584 18698 true y26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y111 : X 10496000 767 3 := moveCond 18584 18696 true y27 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y110 : X 10496320 767 3 := moveCond 18584 18696 true y26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y109 : X 12583296 767 3 := moveCond 18648 18704 true y27 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y108 : X 12583308 767 3 := moveCond 18648 18706 true y26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y107 : X 12595200 767 3 := moveCond 18648 18696 true y27 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y106 : X 12595212 767 3 := moveCond 18648 18697 true y26 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y122 : X 14694862 767 8 := xx (cc y121 (cc y120 (cc y119 (uu ub_14798_4 (cc y118 (cc y117 (cc y116 (cc y115 (cc y114 (uu ub_6342_3 (uu ub_6297798_3 (uu ub_10496010_3 (uu ub_12595584_3 (cc y113 (cc y112 (cc y111 (cc y110 (cc y109 (cc y108 (cc y107 (cc y106 (uu ub_198_2 (uu ub_462_2 (uu ub_6291654_2 (uu ub_10570_1 ee))))))))))))))))))))))))) (@fdone 14694862 8 767 [] qy122 (by decide +kernel) (shTransfer (p := vy122 8) shy122 fa35))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y20 : X 15729135 989 8 := moveCond 18649 18706 true y122 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z9 : E 16236015 989 10 [31] := zz (cc y20 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y21 : X 14680526 957 7 := moveCond 18649 18706 true y9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z10 : E 16236015 957 10 [1082401,31] := zz (cc y21 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y23 : X 429 893 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y82 : X 3148896 975 4 := moveCond 18057 18706 true y23 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y22 : X 5243045 893 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y81 : X 5248160 975 4 := moveCond 18209 18058 false y22 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y83 : X 7347424 975 7 := xx (cc y82 (cc y81 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y24 : X 13631917 893 7 := moveCond 18194 18074 false y83 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z11 : E 16236015 893 10 [2164802,1082401,31] := zz (cc y24 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y25 : X 14680526 765 7 := moveCond 18057 18064 false y9 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z12 : E 16236015 765 10 [4329604,2164802,1082401,31] := zz (cc y25 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y42 : X 15729135 1021 8 := moveCond 18649 18706 true y122 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z13 : E 16236015 1021 10 [8659208,4329604,2164802,1082401,31] := zz (cc y42 ee) (by decide +kernel)
lemma z14 : E 16236015 1021 10 [4329604,2164802,1082401,31] := rootFree_split 8659208 (by decide) z12 z13
lemma z15 : E 16236015 1021 10 [2164802,1082401,31] := rootFree_split 4329604 (by decide) z11 z14
lemma z16 : E 16236015 1021 10 [1082401,31] := rootFree_split 2164802 (by decide) z10 z15
lemma z17 : E 16236015 1021 10 [31] := rootFree_split 1082401 (by decide) z9 z16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y45 : X 7347207 987 7 := moveCond 18595 18576 true y86 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z18 : E 16236015 987 10 [992,31] := zz (cc y45 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z19 : E 16236015 955 10 [1082401,992,31] := zz (cc y48 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y51 : X 13644813 891 7 := moveCond 18185 18074 false y83 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z20 : E 16236015 891 10 [2164802,1082401,992,31] := zz (cc y51 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y54 : X 14694862 763 8 := moveCond 18056 18056 false y122 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z21 : E 16236015 763 10 [4329604,2164802,1082401,992,31] := zz (cc y54 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z22 : E 16236015 1019 10 [8659208,4329604,2164802,1082401,992,31] := zz (uu ub_7347431_7 (uu ub_7576807_8 (uu ub_15744015_7 (uu ub_15744495_8 (uu ub_16235535_8 (uu ub_16236000_8 (uu ub_7399_5 (uu ub_15855_6 (uu ub_236775_6 (uu ub_507375_7 (uu ub_7347207_5 (uu ub_7347424_5 (uu ub_7576583_6 (uu ub_7576800_6 (uu ub_11545611_5 (uu ub_11545963_6 (uu ub_11906048_5 (uu ub_11906400_6 (uu ub_13644813_5 (uu ub_13645229_6 (uu ub_14070784_5 (uu ub_14070797_6 (uu ub_14071213_7 (uu ub_14694414_5 (uu ub_14694848_5 ee))))))))))))))))))))))))) (@fdone 16236015 10 1019 [8659208,4329604,2164802,1082401,992,31] qz22 (by decide +kernel) (shTransfer (p := vz22 10) shz22 fa6))
lemma z23 : E 16236015 1019 10 [4329604,2164802,1082401,992,31] := rootFree_split 8659208 (by decide) z21 z22
lemma z24 : E 16236015 1019 10 [2164802,1082401,992,31] := rootFree_split 4329604 (by decide) z20 z23
lemma z25 : E 16236015 1019 10 [1082401,992,31] := rootFree_split 2164802 (by decide) z19 z24
lemma z26 : E 16236015 1019 10 [992,31] := rootFree_split 1082401 (by decide) z18 z25
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y62 : X 7576583 983 7 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y58 : X 14070784 983 6 := moveCond 18075 18064 false y0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y61 : X 14070797 983 7 := xx (cc y58 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y73 : X 5412000 887 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y72 : X 7569632 895 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y74 : X 7576800 887 7 := xx (uu ub_7347424_5 (cc y73 (ss y72 (by decide) (uu ub_7576576_4 ee)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y60 : X 16220175 983 7 := moveCond 18580 18660 true y74 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y59 : X 16235520 983 7 := xx (cc y58 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y57 : X 506895 983 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y56 : X 7347207 991 6 := moveCond 18585 18576 true y185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y55 : X 11906048 983 6 := moveCond 18075 18056 false y0 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y63 : X 16235535 983 9 := xx (uu ub_15744015_7 (cc y62 (cc y61 (cc y60 (cc y59 (cc y57 (ss y56 (by decide) (cc y55 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z27 : E 16236015 983 10 [31744,992,31] := zz (cc y63 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y66 : X 11906048 951 6 := moveCond 18640 18147 true y185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y67 : X 11906400 951 7 := moveCond 18146 18147 true y184 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y79 : X 15139278 1015 7 := xx (uu ub_15138830_5 (uu ub_15139264_5 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y64 : X 15139278 951 7 := moveCond 18056 18056 false y79 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y80 : X 16220655 1015 8 := xx (cc y79 (uu ub_16220640_6 (uu ub_16220175_6 (uu ub_15729135_6 (uu ub_14057901_6 (uu ub_7569639_6 (uu ub_11895147_5 (uu ub_492015_5 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y65 : X 16220655 951 8 := moveCond 18056 18056 false y80 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z28 : E 16236015 951 10 [1082401,31744,992,31] := zz (uu ub_7576807_8 (uu ub_16235535_8 (uu ub_16236000_8 (cc y66 (cc y67 (cc y64 (cc y65 (uu ub_236775_6 ee)))))))) (@fdone 16236015 10 951 [1082401,31744,992,31] qz28 (by decide +kernel) (shTransfer (p := vz28 10) shz28 fa11))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y69 : X 14057888 887 6 := moveCond 18632 18659 true y185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y71 : X 14071200 887 7 := xx (cc y69 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y188 : X 14070784 1007 6 := moveCond 18075 18064 false y185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y189 : X 14070797 1007 7 := xx (cc y188 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y70 : X 16220640 887 7 := moveCond 18657 18203 true y189 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y68 : X 14070784 887 6 := moveCond 18632 18147 true y185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y75 : X 16236000 887 9 := xx (cc y74 (cc y71 (cc y70 (uu ub_11906400_6 (uu ub_15744480_6 (uu ub_16235520_6 (cc y69 (cc y68 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z29 : E 16236015 887 10 [2164802,1082401,31744,992,31] := zz (cc y75 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y78 : X 15139278 759 8 := moveCond 18120 18056 false y122 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z30 : E 16236015 759 10 [4329604,2164802,1082401,31744,992,31] := zz (cc y78 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z31 : E 16236015 1015 10 [8659208,4329604,2164802,1082401,31744,992,31] := zz (uu ub_7576807_8 (uu ub_16235535_8 (uu ub_16236000_8 (cc y79 (cc y80 (uu ub_236775_6 (uu ub_507375_7 (uu ub_7347431_7 (uu ub_7569639_6 (uu ub_7576583_6 (uu ub_7576800_6 (uu ub_11906048_5 (uu ub_11906400_6 (uu ub_14057888_5 (uu ub_14057901_6 ee))))))))))))))) (@fdone 16236015 10 1015 [8659208,4329604,2164802,1082401,31744,992,31] qz31 (by decide +kernel) (shTransfer (p := vz31 10) shz31 fa15))
lemma z32 : E 16236015 1015 10 [4329604,2164802,1082401,31744,992,31] := rootFree_split 8659208 (by decide) z30 z31
lemma z33 : E 16236015 1015 10 [2164802,1082401,31744,992,31] := rootFree_split 4329604 (by decide) z29 z32
lemma z34 : E 16236015 1015 10 [1082401,31744,992,31] := rootFree_split 2164802 (by decide) z28 z33
lemma z35 : E 16236015 1015 10 [31744,992,31] := rootFree_split 1082401 (by decide) z27 z34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z36 : E 16236015 975 10 [1015808,31744,992,31] := zz (cc y83 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z37 : E 16236015 943 10 [1082401,1015808,31744,992,31] := zz (cc y86 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y89 : X 14070784 879 7 := moveCond 18056 18064 false y86 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z38 : E 16236015 879 10 [2164802,1082401,1015808,31744,992,31] := zz (cc y89 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y92 : X 14694414 751 7 := moveCond 18057 18067 false y83 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z39 : E 16236015 751 10 [4329604,2164802,1082401,1015808,31744,992,31] := zz (cc y92 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y99 : X 14694414 1007 6 := moveCond 18210 18129 false y41 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y98 : X 14694848 1007 6 := moveCond 18082 18122 false y41 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y96 : X 12595596 1007 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y97 : X 10496330 1007 5 := moveCond 18057 18064 false y96 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y95 : X 14680526 1007 5 := moveCond 18084 18136 false y12 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y94 : X 10486090 1007 4 := moveCond 18081 18128 false y35 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y100 : X 14694862 1007 8 := xx (cc y99 (cc y98 (cc y97 (cc y96 (cc y95 (uu ub_14798_4 (cc y94 (cc y93 ee)))))))) (@fdone 14694862 8 1007 [] qy100 (by decide +kernel) (shTransfer (p := vy100 8) shy100 fa23))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z40 : E 16236015 1007 10 [8659208,4329604,2164802,1082401,1015808,31744,992,31] := zz (cc y100 ee) (by decide +kernel)
lemma z41 : E 16236015 1007 10 [4329604,2164802,1082401,1015808,31744,992,31] := rootFree_split 8659208 (by decide) z39 z40
lemma z42 : E 16236015 1007 10 [2164802,1082401,1015808,31744,992,31] := rootFree_split 4329604 (by decide) z38 z41
lemma z43 : E 16236015 1007 10 [1082401,1015808,31744,992,31] := rootFree_split 2164802 (by decide) z37 z42
lemma z44 : E 16236015 1007 10 [1015808,31744,992,31] := rootFree_split 1082401 (by decide) z36 z43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z45 : E 16236015 991 10 [32505856,1015808,31744,992,31] := zz (uu ub_7347431_7 (uu ub_7576807_8 (uu ub_15744015_7 (uu ub_15744495_8 (uu ub_16235535_8 (uu ub_16236000_8 (cc y56 (uu ub_7399_5 (uu ub_15855_6 (uu ub_236775_6 (uu ub_507375_7 (uu ub_7340263_5 (uu ub_7347424_5 (uu ub_7569639_6 (uu ub_7576583_6 (uu ub_7576800_6 (uu ub_11545611_5 (uu ub_11545963_6 (uu ub_11906048_5 (uu ub_11906400_6 (uu ub_13631917_5 (uu ub_13644813_5 (uu ub_13645229_6 (uu ub_14057888_5 (uu ub_14057901_6 ee))))))))))))))))))))))))) (@fdone 16236015 10 991 [32505856,1015808,31744,992,31] qz45 (by decide +kernel) (shTransfer (p := vz45 10) shz45 fa24))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z46 : E 16236015 959 10 [1082401,32505856,1015808,31744,992,31] := zz (uu ub_7347431_7 (uu ub_7576807_8 (uu ub_15744015_7 (uu ub_15744495_8 (uu ub_16235535_8 (uu ub_16236000_8 (uu ub_7399_5 (uu ub_15855_6 (uu ub_236775_6 (uu ub_507375_7 (uu ub_7340263_5 (uu ub_7347207_5 (uu ub_7347424_5 (uu ub_7569639_6 (uu ub_7576583_6 (uu ub_7576800_6 (uu ub_11545611_5 (uu ub_11545963_6 (uu ub_11906048_5 (uu ub_11906400_6 (uu ub_14694414_5 (uu ub_14694848_5 (uu ub_14694862_6 (uu ub_15138830_5 (uu ub_15139264_5 ee))))))))))))))))))))))))) (@fdone 16236015 10 959 [1082401,32505856,1015808,31744,992,31] qz46 (by decide +kernel) (shTransfer (p := vz46 10) shz46 fa29))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y105 : X 15729135 895 8 := moveCond 18649 18706 true y100 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z47 : E 16236015 895 10 [2164802,1082401,32505856,1015808,31744,992,31] := zz (cc y105 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z48 : E 16236015 767 10 [4329604,2164802,1082401,32505856,1015808,31744,992,31] := zz (cc y122 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z49 : E 16236015 1023 10 [8659208,4329604,2164802,1082401,32505856,1015808,31744,992,31] := zz (uu ub_7347431_7 (uu ub_7576807_8 (uu ub_15744015_7 (uu ub_15744495_8 (uu ub_16235535_8 (uu ub_16236000_8 (uu ub_7399_5 (uu ub_15855_6 (uu ub_236775_6 (uu ub_507375_7 (uu ub_7340263_5 (uu ub_7347207_5 (uu ub_7347424_5 (uu ub_7569639_6 (uu ub_7576583_6 (uu ub_7576800_6 (uu ub_11545611_5 (uu ub_11545963_6 (uu ub_11906048_5 (uu ub_11906400_6 (uu ub_13631917_5 (uu ub_13644813_5 (uu ub_13645229_6 (uu ub_14057888_5 (uu ub_14057901_6 (uu ub_14070784_5 (uu ub_14070797_6 (uu ub_14071213_7 (uu ub_14694414_5 (uu ub_14694848_5 (uu ub_14694862_6 (uu ub_15138830_5 (uu ub_15139264_5 (uu ub_15139278_6 (uu ub_15153614_7 (uu ub_15729135_6 (uu ub_15744480_6 (uu ub_16220175_6 (uu ub_16220640_6 (uu ub_16220655_7 ee)))))))))))))))))))))))))))))))))))))))) (@fdone 16236015 10 1023 [8659208,4329604,2164802,1082401,32505856,1015808,31744,992,31] qz49 (by decide +kernel) (shTransfer (p := vz49 10) shz49 fa36))
lemma z50 : E 16236015 1023 10 [4329604,2164802,1082401,32505856,1015808,31744,992,31] := rootFree_split 8659208 (by decide) z48 z49
lemma z51 : E 16236015 1023 10 [2164802,1082401,32505856,1015808,31744,992,31] := rootFree_split 4329604 (by decide) z47 z50
lemma z52 : E 16236015 1023 10 [1082401,32505856,1015808,31744,992,31] := rootFree_split 2164802 (by decide) z46 z51
lemma z53 : E 16236015 1023 10 [32505856,1015808,31744,992,31] := rootFree_split 1082401 (by decide) z45 z52
lemma z54 : E 16236015 1023 10 [1015808,31744,992,31] := rootFree_split 32505856 (by decide) z44 z53
lemma z55 : E 16236015 1023 10 [31744,992,31] := rootFree_split 1015808 (by decide) z35 z54
lemma z56 : E 16236015 1023 10 [992,31] := rootFree_split 31744 (by decide) z26 z55
lemma z57 : E 16236015 1023 10 [31] := rootFree_split 992 (by decide) z17 z56
lemma z58 : E 16236015 1023 10 [] := rootFree_split 31 (by decide) z8 z57
lemma ub_16236015_10 : SubRefute 16236015 10 := subRefute_of_all (subRefuteFrom_of_rootFree z58)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y133 : X 24141559 1022 8 := xx (uu ub_7347431_7 (uu ub_24311_6 (uu ub_24140823_6 (cc y15 ee)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y131 : X 19943027 510 6 := xx (uu ub_19942419_4 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y166 : X 29197152 503 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y128 : X 28312443 510 6 := moveCond 18122 18056 false y166 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y132 : X 28340091 510 8 := xx (uu ub_11545963_6 (uu ub_28339227_6 (cc y131 (cc y128 ee)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y139 : X 31488960 1019 6 := xx (uu ub_14694848_5 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y129 : X 24118007 510 6 := moveCond 18082 18123 false y139 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y127 : X 31458270 510 6 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y130 : X 32506879 510 8 := xx (uu ub_15729135_6 (cc y129 (cc y128 (cc y127 ee)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y126 : X 32537631 510 8 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y125 : X 24311 510 7 := moveCond 18723 18129 false y184 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y124 : X 32767 1022 7 := xx (cc y16 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y123 : X 31488990 510 7 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y134 : X 32538623 510 10 := xx (ss y17 (by decide) (ss y133 (by decide) (cc y132 (cc y130 (cc y126 (uu ub_7347431_7 (uu ub_15744015_7 (ss y16 (by decide) (cc y125 (ss y124 (by decide) (cc y123 (uu ub_11545963_6 (uu ub_13645229_6 (uu ub_14694862_6 (uu ub_15729135_6 ee))))))))))))))) (@fdone 32538623 10 510 [] qy134 (by decide +kernel) (shTransfer (p := vy134 10) shy134 fa45))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z59 : E 33554431 510 11 [] := zz (cc y134 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y138 : X 15744495 1021 9 := xx (cc y42 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y137 : X 16220655 1021 9 := xx (cc y42 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y136 : X 24871671 509 8 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y135 : X 33554400 1021 9 := xx (uu ub_16236000_8 (uu ub_24895200_7 (uu ub_33522656_7 (uu ub_33553408_7 (uu ub_7576800_6 (uu ub_11906400_6 (uu ub_15744480_6 (uu ub_16220640_6 (uu ub_16235520_6 (uu ub_29223936_6 (uu ub_29224800_6 (uu ub_31359904_6 (uu ub_31388672_6 (uu ub_31389600_6 (uu ub_32472000_6 (uu ub_32538592_6 (uu ub_7347424_5 (uu ub_11906048_5 (uu ub_14057888_5 (uu ub_14070784_5 (uu ub_14071200_5 (uu ub_14694848_5 (uu ub_15139264_5 (uu ub_15153600_5 (uu ub_24141536_5 (uu ub_24871648_5 (uu ub_24894464_5 (uu ub_31488960_5 (uu ub_32441280_5 (uu ub_507360_4 (uu ub_777952_4 (uu ub_1048544_4 (uu ub_5412000_4 (uu ub_7576576_4 (uu ub_11895136_4 (uu ub_15744000_4 (uu ub_16220160_4 (uu ub_20564992_4 (uu ub_20565600_4 (uu ub_22708896_4 ee)))))))))))))))))))))))))))))))))))))))) (@fdone 33554400 9 1021 [] qy135 (by decide +kernel) (shTransfer (p := vy135 9) shy135 fa52))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z60 : E 33554431 509 11 [31] := zz (uu ub_16236015_10 (uu ub_24895223_9 (ss y42 (by decide) (ss y138 (by decide) (ss y137 (by decide) (cc y136 (ss y135 (by decide) (uu ub_24311_6 (uu ub_777975_7 (uu ub_7347431_7 (uu ub_7576807_8 (uu ub_16236000_8 (uu ub_24895200_7 (uu ub_31359904_6 (uu ub_33522656_7 ee))))))))))))))) (@fdone 33554431 11 509 [31] qz60 (by decide +kernel) (shTransfer (p := vz60 11) shz60 fa58))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y144 : X 14694862 1019 7 := moveCond 18120 18056 false y79 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y142 : X 7347207 1019 6 := moveCond 18184 18121 false y185 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y162 : X 13644813 1019 6 := moveCond 18068 18072 false y41 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y161 : X 3148899 1019 5 := moveCond 18082 18058 false y14 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y160 : X 7175 1019 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y159 : X 15375 1019 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y158 : X 3148803 1019 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y157 : X 3148896 1019 4 := moveCond 18065 18138 false y35 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y156 : X 5248005 1019 4 := moveCond 18706 18058 false y10 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y155 : X 6297798 1019 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y154 : X 10496320 1019 4 := moveCond 18065 18064 false y35 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y150 : X 12595596 1019 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y153 : X 10496330 1019 4 := moveCond 18057 18064 false y150 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y152 : X 11545952 1019 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y151 : X 12595212 1019 4 := moveCond 18064 18056 false y35 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y163 : X 15744495 1019 9 := xx (uu ub_7347431_7 (uu ub_15744015_7 (cc y144 (uu ub_15855_6 (uu ub_11545963_6 (uu ub_13645229_6 (uu ub_15729135_6 (uu ub_15744480_6 (cc y142 (cc y162 (uu ub_7399_5 (uu ub_7340263_5 (uu ub_7347424_5 (uu ub_11545611_5 (uu ub_13631917_5 (uu ub_14694414_5 (uu ub_14694848_5 (cc y161 (uu ub_14798_4 (uu ub_5248165_4 (uu ub_11534699_4 (uu ub_14680526_4 (uu ub_15744000_4 (cc y160 (cc y159 (cc y158 (cc y157 (cc y156 (cc y155 (cc y154 (cc y153 (cc y152 (cc y151 (cc y150 (uu ub_231_3 (uu ub_495_3 (uu ub_5285_3 (uu ub_6342_3 (uu ub_11627_3 (uu ub_13741_3 ee)))))))))))))))))))))))))))))))))))))))) (@fdone 15744495 9 1019 [] qy163 (by decide +kernel) (shTransfer (p := vy163 9) shy163 fa98))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y149 : X 24141559 1019 8 := moveCond 18082 18058 false y133 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y147 : X 31488030 1019 6 := moveCond 18057 18064 false y139 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y146 : X 23091926 1019 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y148 : X 31488990 1019 8 := xx (cc y144 (cc y147 (cc y139 (uu ub_14694414_5 (uu ub_14694848_5 (cc y146 (uu ub_14798_4 (uu ub_23254_4 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y191 : X 32537631 1007 8 := xx (uu ub_15744015_7 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y145 : X 32537631 1019 8 := moveCond 18184 18121 false y191 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y143 : X 24140823 1019 7 := moveCond 18201 18121 false y184 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y141 : X 28340091 1019 7 := xx (uu ub_11545963_6 (uu ub_28339227_6 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y140 : X 32538592 1019 7 := xx (uu ub_15744480_6 (cc y139 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y164 : X 32538623 1019 10 := xx (cc y163 (cc y149 (cc y148 (cc y145 (uu ub_7347431_7 (uu ub_15744015_7 (cc y144 (cc y143 (cc y141 (cc y140 (uu ub_15855_6 (uu ub_24311_6 (uu ub_32767_6 (uu ub_11545963_6 (uu ub_13645229_6 ee))))))))))))))) (@fdone 32538623 10 1019 [] qy164 (by decide +kernel) (shTransfer (p := vy164 10) shy164 fa99))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z61 : E 33554431 507 11 [992,31] := zz (ss y164 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y172 : X 20565600 503 6 := moveCond 18059 18056 false y131 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y198 : X 24871648 511 6 := xx (uu ub_22708896_4 (uu ub_23790272_3 (uu ub_20546144_3 (uu ub_7569632_3 (uu ub_24870912_2 (uu ub_24117984_2 (uu ub_754400_2 ee))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y167 : X 24871648 503 6 := moveCond 18056 18056 false y198 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y175 : X 777952 503 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y174 : X 22730400 1015 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y176 : X 24895200 503 8 := xx (uu ub_7576800_6 (cc y172 (cc y167 (uu ub_7347424_5 (uu ub_24141536_5 (uu ub_24894464_5 (cc y175 (ss y174 (by decide) ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y177 : X 24871671 503 8 := moveCond 18082 18058 false y176 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y173 : X 29224800 503 8 := moveCond 18059 18056 false y132 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y171 : X 32441310 503 8 := moveCond 18120 18056 false y148 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y165 : X 32441280 503 6 := moveCond 18120 18056 false y139 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y168 : X 33522656 503 8 := xx (uu ub_16220640_6 (uu ub_31359904_6 (cc y167 (cc y166 (cc y165 (uu ub_14057888_5 (uu ub_15139264_5 (uu ub_11895136_4 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z62 : E 33554431 503 11 [31744,992,31] := zz (uu ub_16236015_10 (uu ub_24895223_9 (uu ub_33553439_9 (cc y177 (cc y176 (cc y173 (cc y171 (cc y168 (uu ub_777975_7 (uu ub_7576807_8 (uu ub_16235535_8 (uu ub_16236000_8 (uu ub_24894487_7 (uu ub_29223936_6 (uu ub_31359904_6 ee))))))))))))))) (@fdone 33554431 11 503 [31744,992,31] qz62 (by decide +kernel) (shTransfer (p := vz62 11) shz62 fa111))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y186 : X 11906059 1007 7 := xx (cc y185 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y178 : X 15153166 1007 7 := xx (cc y99 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y180 : X 15138830 1007 6 := moveCond 18723 18129 false y41 (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y181 : X 16220175 1007 7 := xx (cc y180 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y194 : X 3247107 1007 5 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y195 : X 16235535 1007 9 := xx (uu ub_15744015_7 (cc y186 (cc y189 (cc y178 (cc y181 (uu ub_7576583_6 (uu ub_16235520_6 (cc y185 (cc y183 (cc y188 (cc y99 (cc y180 (uu ub_7347207_5 (uu ub_13644813_5 (cc y194 ee))))))))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y192 : X 16235520 1007 7 := xx (cc y183 (cc y188 (uu ub_7576576_4 (uu ub_15744000_4 (uu ub_16220160_4 (uu ub_3247104_3 (uu ub_5411840_3 (uu ub_7347200_3 ee)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y193 : X 33553408 1007 8 := xx (cc y192 (cc y184 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y190 : X 31388701 1007 8 := xx (cc y189 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y187 : X 29223963 1007 8 := xx (cc y186 (cc y184 ee)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y182 : X 33521695 1007 7 := xx (cc y181 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y179 : X 32471070 1007 7 := xx (cc y178 ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y196 : X 33553439 1007 10 := xx (cc y195 (cc y193 (cc y191 (cc y190 (cc y187 (cc y182 (cc y179 (uu ub_24894487_7 (uu ub_1047583_5 ee))))))))) (@fdone 33553439 10 1007 [] qy196 (by decide +kernel) (shTransfer (p := vy196 10) shy196 fa119))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z63 : E 33554431 495 11 [1015808,31744,992,31] := zz (ss y196 (by decide) ee) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma y197 : X 23812800 511 4 := xx ee (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z64 : E 33554431 511 11 [32505856,1015808,31744,992,31] := zz (uu ub_24895223_9 (uu ub_33553439_9 (uu ub_24311_6 (uu ub_24140823_6 (cc y198 (uu ub_28339227_6 (uu ub_29223936_6 (uu ub_31359904_6 (uu ub_31388672_6 (uu ub_7340263_5 (uu ub_7347424_5 (uu ub_13631917_5 (uu ub_14694414_5 (uu ub_14694848_5 (uu ub_15138830_5 (uu ub_15139264_5 (uu ub_23254_4 (uu ub_688821_4 (uu ub_709653_4 (uu ub_721622_4 (uu ub_19942419_4 (uu ub_20564992_4 (cc y197 (uu ub_20083_3 (uu ub_642656_3 (uu ub_19923571_3 (uu ub_23789590_3 (uu ub_22729728_4 ee)))))))))))))))))))))))))))) (@fdone 33554431 11 511 [32505856,1015808,31744,992,31] qz64 (by decide +kernel) (shTransfer (p := vz64 11) shz64 fa123))
lemma z65 : E 33554431 511 11 [1015808,31744,992,31] := rootFree_split 32505856 (by decide) z63 z64
lemma z66 : E 33554431 511 11 [31744,992,31] := rootFree_split 1015808 (by decide) z62 z65
lemma z67 : E 33554431 511 11 [992,31] := rootFree_split 31744 (by decide) z61 z66
lemma z68 : E 33554431 511 11 [31] := rootFree_split 992 (by decide) z60 z67
lemma z69 : E 33554431 511 11 [] := rootFree_split 31 (by decide) z59 z68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma z70 : E 33554431 1023 11 [17318416] := zz (uu ub_16236015_10 ee) (by decide +kernel)
lemma z71 : E 33554431 1023 11 [] := rootFree_split 17318416 (by decide) z69 z70
lemma ub_33554431_11 : SubRefute 33554431 11 := subRefute_of_all (subRefuteFrom_of_rootFree z71)

lemma main_refute : SubRefute 33554431 11 := ub_33554431_11

theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 11)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 5) (v : Fin 5) => (9672835 : ℕ).testBit (5 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avM CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 10
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := build_mono (to_buildM C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 10 X_FULL (avM CELL_FULL) hX_wlen hX_len hinv C.output hfin) hs
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb



open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover PEqualNP.Represents

def C : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [8, 4]⟩,
        ⟨GateOp.or, [1, 2]⟩,
        ⟨GateOp.or, [11, 3]⟩,
        ⟨GateOp.and, [7, 12]⟩,
        ⟨GateOp.or, [0, 3]⟩,
        ⟨GateOp.or, [14, 4]⟩,
        ⟨GateOp.and, [5, 15]⟩,
        ⟨GateOp.or, [10, 13]⟩,
        ⟨GateOp.or, [14, 2]⟩,
        ⟨GateOp.and, [6, 18]⟩,
        ⟨GateOp.or, [17, 19]⟩,
        ⟨GateOp.or, [20, 16]⟩ ]
    output := 21 }

theorem fanInTwo_C : FanInTwo C := by
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

theorem readsBack_C : ReadsBack 10 C := by
  intro i hi w hw
  simp only [C, List.length_cons, List.length_nil] at hi
  interval_cases i <;> simp [C, gateAt] at hw <;> rcases hw with rfl | rfl <;> omega

theorem size_C : C.size ≤ 12 := by decide

theorem rep_C : Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672835 (5 * i.val + j.val)) C := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide


end PEqualNP.Outside.V_meta_123628__k12_aux

open PEqualNP.Outside.V_meta_123628__k12_aux in
theorem PEqualNP.Outside.V_meta_123628__k12 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672835 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672835 (5 * i.val + j.val)) C →
  12 ≤ C.size)) := by
  refine ⟨⟨C, fanInTwo_C, readsBack_C, size_C, rep_C⟩, ?_⟩
  intro circ hf _ hrep
  by_contra h
  exact refute_core circ (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hrep
