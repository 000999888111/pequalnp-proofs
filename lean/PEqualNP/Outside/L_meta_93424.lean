import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_93424

section Live

variable {α : Type} [DecidableEq α]

def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k + 1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k + 1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

theorem compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

theorem live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k + 1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

theorem live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

theorem first_live {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal (k + 1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, tail⟩
      · exact .inl done
      · exact .inr ⟨a, ha, b, hb, hab, z, hz, hn, r, hs, Or.inl tail⟩
    · exact .inr step

end Live

abbrev W := BitVec 256

def ops (x y : W) : List W := [x &&& y, x ||| y, x &&& ~~~y, y &&& ~~~x]
def sep (x : W) : BitVec 128 := ((x >>> 128) ^^^ x).setWidth 128
def cuts (ws : List W) : BitVec 128 := ws.foldr (fun w v => sep w ||| v) 0
def goal : W := (-1 : BitVec 128) ++ (0 : BitVec 128)
def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a, rest) :: (singles rest).map (fun (b, bs) => (b, a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b, bs) => (a, b, bs)) ++
      (pairs rest).map (fun (b, c, bs) => (b, c, a :: bs))

theorem pick_one {α : Type} {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a, rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a, rest), hm, rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

theorem pick_two {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a, b, rest) ∈ pairs ws ∨ (b, a, rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b, r), hm, rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r, .inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a, r), hm, rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_,
          (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a, b, r), hm, rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b, a, r), hm, rfl⟩))

abbrev basicOps (a b : W) : Finset W := (ops a b).toFinset

def differs (i : Fin 128) (w : W) : Prop :=
  w.getLsbD (128+i.val) ≠ w.getLsbD i.val

theorem ops_differs (i : Fin 128) (a b : W) (z : W) (hz : z ∈ basicOps a b)
    (hd : differs i z) : differs i a ∨ differs i b := by
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
  by_contra! fail
  obtain ⟨ha,hb⟩ := fail
  apply hd
  unfold differs at ha hb
  simp only [not_not] at ha hb
  have hi : 128+i.val < 256 := by omega
  have hi' : i.val < 256 := by omega
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hi, hi', decide_true,
      Bool.true_and, ha, hb]

theorem cuts_spec (ws : List W) (i : Fin 128) :
    (cuts ws).getLsbD i.val = true ↔ ∃ w ∈ ws, differs i w := by
  induction ws with
  | nil => simp [cuts]
  | cons a rest ih =>
    change (sep a ||| cuts rest).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih]
    have bx (p q : Bool) : Bool.xor p q = true ↔ p ≠ q := by cases p <;> cases q <;> decide
    simp [sep, i.isLt, differs, Nat.add_comm, bx]

theorem cuts_full {g : W} (hg : g = goal ∨ g = ~~~goal) {k : ℕ} {ws : List W}
    (h : live basicOps g k ws.toFinset) : cuts ws = -1 := by
  have hd : ∀ i, differs i g := by rcases hg with rfl | rfl <;> unfold differs <;> decide +kernel
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hw := live_separates (differs ⟨j, hj⟩) (hd ⟨j,hj⟩) (ops_differs ⟨j, hj⟩) h
  have hbit := (cuts_spec ws ⟨j, hj⟩).mpr (by simpa using hw)
  change (cuts ws)[j] = (BitVec.allOnes 128)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

theorem ops_swap (a b : W) : basicOps a b = basicOps b a := by
  ext z
  simp only [basicOps, ops, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  rw [BitVec.and_comm a b, BitVec.or_comm a b]
  tauto

def keepChoices (a b : W) (r : List W) : List (List W) := [r, a :: r, b :: r, a :: b :: r]

theorem recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simp [hp.mem_iff]
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by
      rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a :: b :: r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a :: r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b :: r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

theorem singleton_list {goal : W} {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

def insertW (x : W) : List W → List W
  | [] => [x]
  | y :: ys => if x.toNat ≤ y.toNat then x :: y :: ys else y :: insertW x ys

def canon : List W → List W
  | [] => []
  | x :: xs => insertW x (canon xs)

theorem insertW_perm (x : W) : ∀ l : List W, (insertW x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertW
    split
    · exact List.Perm.refl _
    · exact ((insertW_perm x ys).cons y).trans (List.Perm.swap _ _ _)

theorem canon_perm : ∀ l : List W, (canon l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (insertW_perm x (canon xs)).trans ((canon_perm xs).cons x)

def dispatch (extra : ℕ) (next : ℕ → List W → Bool) (a b : W) (r : List W) : Bool :=
  let base := cuts r
  (ops a b).any fun w =>
    let v := sep w ||| base
    ((v == -1) && next extra (w :: r)) ||
    ((extra != 0) && (((v ||| sep a == -1) && next (extra - 1) (w :: a :: r)) ||
                       ((v ||| sep b == -1) && next (extra - 1) (w :: b :: r)))) ||
    ((extra ≥ 2) && (v ||| sep a ||| sep b == -1) && next (extra - 2) (w :: a :: b :: r))

def optimized : ℕ → ℕ → List W → Bool
  | 0, _, ws => (ws == [goal] || ws == [~~~goal])
  | k + 1, extra, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch extra (fun e l => optimized k e (canon l)) a b r)

theorem dispatch_complete {k extra : ℕ} {a b z : W} {r kept : List W}
    (next : ℕ → List W → Bool)
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (he : extra + r.length = k) (hn : kept.length ≤ k)
    (hc : cuts (z :: kept) = -1) (ht : next (k - kept.length) (z :: kept) = true) :
    dispatch extra next a b r = true := by
  apply List.any_eq_true.mpr
  refine ⟨z, List.mem_toFinset.mp hz, ?_⟩
  simp [keepChoices] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [cuts, List.foldr_cons] at hc ⊢ <;>
    (try simp only [List.length_cons] at *) <;>
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]
  · left; left; exact ⟨hc, by convert ht using 2; omega⟩
  · left; right; exact ⟨by omega, .inl ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · left; right; exact ⟨by omega, .inr ⟨by convert hc using 1; ac_rfl, by convert ht using 2; omega⟩⟩
  · right; exact ⟨⟨by omega, by convert hc using 1; ac_rfl⟩, by convert ht using 2; omega⟩

theorem optimized_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (ws : List W) (extra : ℕ) (hn : ws.Nodup)
    (room : extra + ws.length = n + 1) (h : live basicOps g n ws.toFinset) :
    optimized n extra ws = true := by
  induction n generalizing ws extra with
  | zero => rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn h]
  | succ k ih =>
    rcases first_live h with done | ⟨a, ha, b, hb, hab, z, hz, hout, needed, hs, tail⟩
    · rcases hg with rfl | rfl <;> simp [optimized, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a :: b :: r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          dispatch extra (fun e l => optimized k e (canon l)) a b r = true := by
        obtain ⟨kept, hk, hnk, hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z :: kept).Nodup := List.nodup_cons.mpr ⟨hznew, hnk⟩
        have hl : live basicOps g k (z :: kept).toFinset := by
          simpa [hfin] using tail
        have hc := live_card hl
        rw [List.toFinset_card_of_nodup hnd, List.length_cons] at hc
        have len := perm.length_eq
        simp only [List.length_cons] at len
        have hcn : (canon (z :: kept)).Perm (z :: kept) := canon_perm _
        apply dispatch_complete (k := k) (extra := extra) (fun e l => optimized k e (canon l)) hop hk (by omega) (by omega) (cuts_full hg hl)
        refine ih _ _ (hcn.nodup_iff.mpr hnd) ?_ (by rw [List.toFinset_eq_of_perm _ _ hcn]; exact hl)
        rw [hcn.length_eq]; simp; omega
      simp only [optimized, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a, b, r), direct, go hp hs hz⟩
      · exact ⟨(b, a, r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

def search (n : ℕ) (inputs : List W) : Bool :=
  inputs.sublists.any fun ws =>
    decide (ws.length ≤ n+1) && (cuts ws == -1) && optimized n (n+1-ws.length) (canon ws)

theorem search_complete {g : W} (hg : g = goal ∨ g = ~~~goal) (n : ℕ) (inputs : List W)
    (hn : inputs.Nodup) (h : build basicOps g n inputs.toFinset) : search n inputs = true := by
  classical
  obtain ⟨s,hs,hl⟩ := compress h
  let ws := inputs.filter (· ∈ s)
  have eq : ws.toFinset = s := by
    ext w
    simp only [ws, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hw => List.mem_toFinset.mp (hs hw)
  have hnd : ws.Nodup := hn.filter _
  have hl' : live basicOps g n ws.toFinset := eq.symm ▸ hl
  have sz := live_card hl'
  rw [List.toFinset_card_of_nodup hnd] at sz
  have hcn : (canon ws).Perm ws := canon_perm ws
  have hopt : optimized n (n+1-ws.length) (canon ws) = true :=
    optimized_complete hg n (canon ws) _ (hcn.nodup_iff.mpr hnd) (by rw [hcn.length_eq]; omega) (by rw [List.toFinset_eq_of_perm _ _ hcn]; exact hl')
  exact List.any_eq_true.mpr ⟨ws,List.mem_sublists.mpr (List.filter_sublist ..),
    by simp [sz, cuts_full hg hl', hopt]⟩

def kidsOf (extra : ℕ) (a b : W) (r : List W) (w : W) : List (ℕ × List W) :=
  let v := sep w ||| cuts r
  (if v == -1 then [(extra, canon (w :: r))] else []) ++
  (if extra != 0 && (v ||| sep a == -1) then [(extra - 1, canon (w :: a :: r))] else []) ++
  (if extra != 0 && (v ||| sep b == -1) then [(extra - 1, canon (w :: b :: r))] else []) ++
  (if extra ≥ 2 && (v ||| sep a ||| sep b == -1) then [(extra - 2, canon (w :: a :: b :: r))] else [])

def children (c : ℕ × List W) : List (ℕ × List W) :=
  (pairs c.2).flatMap fun p => (ops p.1 p.2.1).flatMap fun w => kidsOf c.1 p.1 p.2.1 p.2.2 w

def goalFree (ws : List W) : Bool := !(ws == [goal] || ws == [~~~goal])

theorem dispatch_false {extra k : ℕ} {a b : W} {r : List W}
    (h : ∀ w ∈ ops a b, ∀ c ∈ kidsOf extra a b r w, optimized k c.1 c.2 = false) :
    dispatch extra (fun e l => optimized k e (canon l)) a b r = false := by
  unfold dispatch
  rw [List.any_eq_false]
  intro w hw hcon
  have h1 := h w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hcon
  rcases hcon with (⟨hv, hn⟩ | ⟨hx, (⟨hv, hn⟩ | ⟨hv, hn⟩)⟩) | ⟨⟨hx, hv⟩, hn⟩
  · have := h1 (extra, canon (w :: r)) (by simp [kidsOf, hv])
    simp_all
  · have := h1 (extra - 1, canon (w :: a :: r)) (by simp [kidsOf, hv, hx])
    simp_all
  · have := h1 (extra - 1, canon (w :: b :: r)) (by simp [kidsOf, hv, hx])
    simp_all
  · have := h1 (extra - 2, canon (w :: a :: b :: r)) (by simp [kidsOf, hv, hx])
    simp_all

theorem opt_false {k e : ℕ} {ws : List W} (hg : goalFree ws = true)
    (h : ∀ c ∈ children (e, ws), optimized k c.1 c.2 = false) :
    optimized (k + 1) e ws = false := by
  unfold optimized
  rw [Bool.or_eq_false_iff]
  refine ⟨by simpa [goalFree] using hg, ?_⟩
  rw [List.any_eq_false]
  rintro ⟨a, b, r⟩ hx hcon
  have key := dispatch_false (extra := e) (k := k) (a := a) (b := b) (r := r)
    (fun w hw c hc => h c (List.mem_flatMap.mpr ⟨(a, b, r), hx, List.mem_flatMap.mpr ⟨w, hw, hc⟩⟩))
  simp_all

def FalseAt (k : ℕ) (L : List (ℕ × List W)) : Prop := ∀ c ∈ L, optimized k c.1 c.2 = false

theorem falseAt_expand {k : ℕ} {L : List (ℕ × List W)}
    (hg : ∀ c ∈ L, goalFree c.2 = true) (h : FalseAt k (L.flatMap children)) : FalseAt (k + 1) L := by
  intro c hc
  exact opt_false (hg c hc) (fun c' hc' => h c' (List.mem_flatMap.mpr ⟨c, hc, hc'⟩))

def expandN : ℕ → List (ℕ × List W) → List (ℕ × List W)
  | 0, L => L
  | d + 1, L => expandN d (L.flatMap children)

def allGoalFree : ℕ → List (ℕ × List W) → Bool
  | 0, _ => true
  | d + 1, L => L.all (fun c => goalFree c.2) && allGoalFree d (L.flatMap children)

theorem falseAt_expandN : ∀ (d : ℕ) {j : ℕ} {L : List (ℕ × List W)},
    allGoalFree d L = true → FalseAt j (expandN d L) → FalseAt (j + d) L
  | 0, _, _, _, h => h
  | d + 1, j, L, hg, h => by
    simp only [allGoalFree, Bool.and_eq_true, List.all_eq_true] at hg
    exact falseAt_expand hg.1 (falseAt_expandN d hg.2 h)

def level0 (n : ℕ) (inputs : List W) : List (ℕ × List W) :=
  (inputs.sublists.filter (fun ws => decide (ws.length ≤ n + 1) && (cuts ws == -1))).map
    (fun ws => (n + 1 - ws.length, canon ws))

theorem search_of_false {n : ℕ} {inputs : List W} (h : FalseAt n (level0 n inputs)) :
    search n inputs = false := by
  unfold search
  rw [List.any_eq_false]
  intro ws hws hcon
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcon
  obtain ⟨⟨hl, hc⟩, ho⟩ := hcon
  have hmem : (n + 1 - ws.length, canon ws) ∈ level0 n inputs := by
    simp only [level0, List.mem_map, List.mem_filter]
    exact ⟨ws, ⟨hws, by simp [hl, hc]⟩, rfl⟩
  have := h _ hmem
  simp_all

theorem search_false_of_chunks {n d j : ℕ} {inputs : List W} (hj : j + d = n)
    (hg : allGoalFree d (level0 n inputs) = true)
    (hl : FalseAt j (expandN d (level0 n inputs))) : search n inputs = false := by
  subst hj
  exact search_of_false (falseAt_expandN d hg hl)

def chunkOK (j : ℕ) (L : List (ℕ × List W)) : Bool := L.all fun c => !optimized j c.1 c.2

theorem falseAt_of_chunkOK {j : ℕ} {L : List (ℕ × List W)} (h : chunkOK j L = true) : FalseAt j L := by
  intro c hc
  have := List.all_eq_true.mp h c hc
  simpa using this

def hashW (acc : ℕ) (w : W) : ℕ := (acc * 31 + w.toNat) % 1000003

def hashS (nb : ℕ) (c : ℕ × List W) : ℕ := (c.2.foldl hashW c.1) % nb

def inB (bk : List (List (ℕ × List W))) (c : ℕ × List W) : Bool :=
  (bk.getD (hashS bk.length c) []).any fun x => decide (x = c)

theorem inB_mem {bk : List (List (ℕ × List W))} {c : ℕ × List W} (h : inB bk c = true) :
    c ∈ bk.flatten := by
  unfold inB at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, hxc⟩ := h
  have hxc' : x = c := of_decide_eq_true hxc
  subst hxc'
  rw [List.mem_flatten]
  by_cases hi : hashS bk.length x < bk.length
  · exact ⟨bk.getD (hashS bk.length x) [], by simp [List.getD_eq_getElem?_getD, hi], hx⟩
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi)] at hx

def windowsF (j : ℕ) (L : List (List (ℕ × List W))) (a : ℕ) : List ℕ → Bool
  | [] => (L.drop a).isEmpty
  | s :: rest => chunkOK j ((L.drop a).take s).flatten && windowsF j L (a + s) rest

theorem falseAt_of_windowsF {j : ℕ} {L : List (List (ℕ × List W))} :
    ∀ (sizes : List ℕ) (a : ℕ), windowsF j L a sizes = true → FalseAt j (L.drop a).flatten
  | [], a, h => by
    intro c hc
    simp only [windowsF, List.isEmpty_iff] at h
    rw [h] at hc
    simp at hc
  | s :: rest, a, h => by
    simp only [windowsF, Bool.and_eq_true] at h
    have h1 := falseAt_of_chunkOK h.1
    have h2 := falseAt_of_windowsF rest (a + s) h.2
    intro c hc
    have split : L.drop a = (L.drop a).take s ++ L.drop (a + s) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [split, List.flatten_append] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

theorem windowsF_cons {j : ℕ} {L : List (List (ℕ × List W))} {a s : ℕ} {rest : List ℕ}
    (h1 : chunkOK j ((L.drop a).take s).flatten = true)
    (h2 : windowsF j L (a + s) rest = true) : windowsF j L a (s :: rest) = true := by
  simp [windowsF, h1, h2]

theorem windowsF_nil {j : ℕ} {L : List (List (ℕ × List W))} {a : ℕ} (h : (L.drop a).isEmpty = true) :
    windowsF j L a [] = true := h

theorem dispatch_mono {extra : ℕ} {n1 n2 : ℕ → List W → Bool} (a b : W) (r : List W)
    (h : ∀ e l, n2 e l = true → n1 e l = true) :
    dispatch extra n2 a b r = true → dispatch extra n1 a b r = true := by
  unfold dispatch
  simp only [List.any_eq_true]
  rintro ⟨w, hw, hx⟩
  refine ⟨w, hw, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hx ⊢
  rcases hx with (⟨hv, hn⟩ | ⟨hx1, (⟨hv, hn⟩ | ⟨hv, hn⟩)⟩) | ⟨⟨hx1, hv⟩, hn⟩
  · exact Or.inl (Or.inl ⟨hv, h _ _ hn⟩)
  · exact Or.inl (Or.inr ⟨hx1, Or.inl ⟨hv, h _ _ hn⟩⟩)
  · exact Or.inl (Or.inr ⟨hx1, Or.inr ⟨hv, h _ _ hn⟩⟩)
  · exact Or.inr ⟨⟨hx1, hv⟩, h _ _ hn⟩

def optB (S : ℕ × List W → Bool) : ℕ → ℕ → List W → Bool
  | 0, e, ws => S (e, ws)
  | k + 1, e, ws => (ws == [goal] || ws == [~~~goal]) ||
    (pairs ws).any (fun (a, b, r) => dispatch e (fun e' l => optB S k e' (canon l)) a b r)

theorem optB_sound (S : ℕ × List W → Bool) (J : ℕ)
    (hS : ∀ c, S c = false → optimized J c.1 c.2 = false) :
    ∀ (k e : ℕ) (ws : List W), optB S k e ws = false → optimized (J + k) e ws = false
  | 0, e, ws, h => hS (e, ws) h
  | k + 1, e, ws, h => by
    have ih := optB_sound S J hS k
    unfold optB at h
    rw [Bool.or_eq_false_iff] at h
    show optimized ((J + k) + 1) e ws = false
    unfold optimized
    rw [Bool.or_eq_false_iff]
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    rw [List.any_eq_false] at h2 ⊢
    rintro ⟨a, b, r⟩ hp hcon
    apply h2 (a, b, r) hp
    refine dispatch_mono a b r ?_ hcon
    intro e' l hl
    by_contra hne
    have hf : optB S k e' (canon l) = false := by simpa using hne
    have := ih e' (canon l) hf
    simp_all

def chunkB (S : ℕ × List W → Bool) (d : ℕ) (L : List (ℕ × List W)) : Bool :=
  L.all fun c => !optB S d c.1 c.2

def windowsG (f : List (ℕ × List W) → Bool) (L : List (ℕ × List W)) (a : ℕ) : List ℕ → Bool
  | [] => (L.drop a).isEmpty
  | s :: rest => f ((L.drop a).take s) && windowsG f L (a + s) rest

theorem windowsG_sound {f : List (ℕ × List W) → Bool} {P : ℕ × List W → Prop}
    (hf : ∀ X, f X = true → ∀ c ∈ X, P c) {L : List (ℕ × List W)} :
    ∀ (sizes : List ℕ) (a : ℕ), windowsG f L a sizes = true → ∀ c ∈ L.drop a, P c
  | [], a, h => by
    intro c hc
    simp only [windowsG, List.isEmpty_iff] at h
    rw [h] at hc
    simp at hc
  | s :: rest, a, h => by
    simp only [windowsG, Bool.and_eq_true] at h
    have h1 := hf _ h.1
    have h2 := windowsG_sound hf rest (a + s) h.2
    intro c hc
    have split : L.drop a = (L.drop a).take s ++ L.drop (a + s) := by
      rw [← List.drop_drop, List.take_append_drop]
    rw [split] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

theorem windowsG_cons {f : List (ℕ × List W) → Bool} {L : List (ℕ × List W)} {a s : ℕ} {rest : List ℕ}
    (h1 : f ((L.drop a).take s) = true) (h2 : windowsG f L (a + s) rest = true) :
    windowsG f L a (s :: rest) = true := by
  simp [windowsG, h1, h2]

theorem windowsG_nil {f : List (ℕ × List W) → Bool} {L : List (ℕ × List W)} {a : ℕ}
    (h : (L.drop a).isEmpty = true) : windowsG f L a [] = true := h

theorem search_false_B {n dp J d : ℕ} {inputs : List W} {bk : List (List (ℕ × List W))} {sa sb : List ℕ}
    (hj : J + d + dp = n)
    (hg : allGoalFree dp (level0 n inputs) = true)
    (hB : windowsF J bk 0 sb = true)
    (hA : windowsG (chunkB (fun c => !inB bk c) d) (expandN dp (level0 n inputs)) 0 sa = true) :
    search n inputs = false := by
  have hBF : FalseAt J bk.flatten := by
    have := falseAt_of_windowsF sb 0 hB
    simpa using this
  have hS : ∀ c, (fun c => !inB bk c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB bk c = true := by simpa using hc
    exact hBF c (inB_mem hin)
  have hP : ∀ c ∈ (expandN dp (level0 n inputs)).drop 0, optB (fun c => !inB bk c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB bk c) d c.1 c.2 = false) ?_ sa 0 hA
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  have hF : FalseAt (J + d) (expandN dp (level0 n inputs)) := by
    intro c hc
    exact optB_sound _ J hS d c.1 c.2 (hP c (by simpa using hc))
  exact search_false_of_chunks (j := J + d) (d := dp) hj hg hF

theorem getD_mem_or_nil {α : Type} (l : List (List α)) (i : ℕ) :
    l.getD i [] ∈ l ∨ l.getD i [] = [] := by
  by_cases hi : i < l.length
  · left
    simp [List.getD_eq_getElem?_getD, hi]
  · right
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hi)]

def inB2 (g nb : ℕ) (bk2 : List (List (List (ℕ × List W)))) (c : ℕ × List W) : Bool :=
  ((bk2.getD (hashS nb c / g) []).getD (hashS nb c % g) []).any fun x => decide (x = c)

theorem inB2_mem {g nb : ℕ} {bk2 : List (List (List (ℕ × List W)))} {c : ℕ × List W}
    (h : inB2 g nb bk2 c = true) : c ∈ bk2.flatten.flatten := by
  unfold inB2 at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, hxc⟩ := h
  have hxc' : x = c := of_decide_eq_true hxc
  subst hxc'
  have hG := getD_mem_or_nil bk2 (hashS nb x / g)
  have hB := getD_mem_or_nil (bk2.getD (hashS nb x / g) []) (hashS nb x % g)
  rw [List.mem_flatten]
  rcases hB with hB | hB
  · rcases hG with hG | hG
    · exact ⟨_, List.mem_flatten.mpr ⟨_, hG, hB⟩, hx⟩
    · rw [hG] at hB
      simp at hB
  · rw [hB] at hx
    simp at hx

theorem search_false_B2 {n dp J d g nb : ℕ} {inputs : List W} {bk2 : List (List (List (ℕ × List W)))} {sa sb : List ℕ}
    (hj : J + d + dp = n)
    (hg : allGoalFree dp (level0 n inputs) = true)
    (hB : windowsF J bk2.flatten 0 sb = true)
    (hA : windowsG (chunkB (fun c => !inB2 g nb bk2 c) d) (expandN dp (level0 n inputs)) 0 sa = true) :
    search n inputs = false := by
  have hBF : FalseAt J bk2.flatten.flatten := by
    have := falseAt_of_windowsF sb 0 hB
    simpa using this
  have hS : ∀ c, (fun c => !inB2 g nb bk2 c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g nb bk2 c = true := by simpa using hc
    exact hBF c (inB2_mem hin)
  have hP : ∀ c ∈ (expandN dp (level0 n inputs)).drop 0, optB (fun c => !inB2 g nb bk2 c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB2 g nb bk2 c) d c.1 c.2 = false) ?_ sa 0 hA
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  have hF : FalseAt (J + d) (expandN dp (level0 n inputs)) := by
    intro c hc
    exact optB_sound _ J hS d c.1 c.2 (hP c (by simpa using hc))
  exact search_false_of_chunks (j := J + d) (d := dp) hj hg hF

theorem search_false_C2 {n dp J d g1 nb1 g2 nb2 : ℕ} {inputs : List W}
    {bkA bkB : List (List (List (ℕ × List W)))} {sa sb sc : List ℕ}
    (hj : J + 1 + d + dp = n)
    (hg : allGoalFree dp (level0 n inputs) = true)
    (hC : windowsF J bkB.flatten 0 sc = true)
    (hB : windowsG (chunkB (fun c => !inB2 g2 nb2 bkB c) 1) bkA.flatten.flatten 0 sb = true)
    (hA : windowsG (chunkB (fun c => !inB2 g1 nb1 bkA c) d) (expandN dp (level0 n inputs)) 0 sa = true) :
    search n inputs = false := by
  have hCF : FalseAt J bkB.flatten.flatten := by
    have := falseAt_of_windowsF sc 0 hC
    simpa using this
  have hS2 : ∀ c, (fun c => !inB2 g2 nb2 bkB c) c = false → optimized J c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g2 nb2 bkB c = true := by simpa using hc
    exact hCF c (inB2_mem hin)
  have hP2 : ∀ c ∈ bkA.flatten.flatten, optimized (J + 1) c.1 c.2 = false := by
    have h1 : ∀ c ∈ (bkA.flatten.flatten).drop 0, optB (fun c => !inB2 g2 nb2 bkB c) 1 c.1 c.2 = false := by
      refine windowsG_sound (P := fun c => optB (fun c => !inB2 g2 nb2 bkB c) 1 c.1 c.2 = false) ?_ sb 0 hB
      intro X hX c hc
      have := List.all_eq_true.mp hX c hc
      simpa using this
    intro c hc
    exact optB_sound _ J hS2 1 c.1 c.2 (h1 c (by simpa using hc))
  have hS1 : ∀ c, (fun c => !inB2 g1 nb1 bkA c) c = false → optimized (J + 1) c.1 c.2 = false := by
    intro c hc
    have hin : inB2 g1 nb1 bkA c = true := by simpa using hc
    exact hP2 c (inB2_mem hin)
  have hP : ∀ c ∈ (expandN dp (level0 n inputs)).drop 0, optB (fun c => !inB2 g1 nb1 bkA c) d c.1 c.2 = false := by
    refine windowsG_sound (P := fun c => optB (fun c => !inB2 g1 nb1 bkA c) d c.1 c.2 = false) ?_ sa 0 hA
    intro X hX c hc
    have := List.all_eq_true.mp hX c hc
    simpa using this
  have hF : FalseAt (J + 1 + d) (expandN dp (level0 n inputs)) := by
    intro c hc
    exact optB_sound _ (J + 1) hS1 d c.1 c.2 (hP c (by simpa using hc))
  exact search_false_of_chunks (j := J + 1 + d) (d := dp) hj hg hF

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def holds (av : Finset W) (z : W) : Prop :=
  z = 0 ∨ z = ~~~0 ∨ ∃ a ∈ av, z = a ∨ z = ~~~a

theorem holds_insert {av : Finset W} {z a : W} (h : holds av z) : holds (insert a av) z := by
  rcases h with h|h|⟨u,hu,he⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨u,Finset.mem_insert_of_mem hu,he⟩)

theorem holds_not {av : Finset W} {z : W} (h : holds av z) : holds av (~~~z) := by
  rcases h with rfl|rfl|⟨a,ha,he⟩
  · exact .inr (.inl rfl)
  · exact .inl BitVec.not_not
  · rcases he with he|he <;> rw [he]
    · exact .inr (.inr ⟨a, ha, .inr rfl⟩)
    · exact .inr (.inr ⟨a, ha, .inl BitVec.not_not⟩)

def reachable (av : Finset W) (z : W) : Prop :=
  holds av z ∨ ∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ w ∈ basicOps a b, holds (insert w av) z

theorem reachable_not {av : Finset W} {z : W} (h : reachable av z) : reachable av (~~~z) := by
  rcases h with h|⟨a,ha,b,hb,ne,w,hop,hw⟩
  · exact .inl (holds_not h)
  · exact .inr ⟨a,ha,b,hb,ne,w,hop,holds_not hw⟩

set_option maxRecDepth 5000 in
theorem and_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x &&& y) := by
  have const : holds av (0 : W) := .inl rfl
  have oldx := hx
  rcases hx with rfl|rfl|⟨a,ha,ea⟩
  · rw [show (0 : W) &&& y = 0 from BitVec.zero_and]; exact .inl const
  · change reachable av (BitVec.allOnes 256 &&& y)
    rw [BitVec.allOnes_and]; exact .inl hy
  rcases hy with rfl|rfl|⟨b,hb,eb⟩
  · rw [show x &&& (0 : W) = 0 from BitVec.and_zero]; exact .inl const
  · change reachable av (x &&& BitVec.allOnes 256)
    rw [BitVec.and_allOnes]; exact .inl oldx
  by_cases h : a = b
  · subst b
    rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb] <;>
      simp only [BitVec.and_self, BitVec.and_not_self, BitVec.not_and_self] <;>
      first | exact .inl const | exact .inl (.inr (.inr ⟨a,ha,.inl rfl⟩)) |
        exact .inl (.inr (.inr ⟨a,ha,.inr rfl⟩))
  have add (w : W) (hw : w ∈ basicOps a b) (z : W) (hz : z = w ∨ z = ~~~w) :
      reachable av z :=
    .inr ⟨a,ha,b,hb,h,w,hw,.inr (.inr ⟨w,Finset.mem_insert_self ..,hz⟩)⟩
  rcases ea with ea|ea <;> rcases eb with eb|eb <;> rw [ea,eb]
  · exact add _ (by simp [basicOps,ops] : a &&& b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : a &&& ~~~b ∈ basicOps a b) _ (.inl rfl)
  · exact add _ (by simp [basicOps,ops] : b &&& ~~~a ∈ basicOps a b) _ (.inl (BitVec.and_comm ..))
  · exact add _ (by simp [basicOps,ops] : a ||| b ∈ basicOps a b) _ (.inr BitVec.not_or.symm)

theorem or_reach {av : Finset W} {x y : W} (hx : holds av x) (hy : holds av y) :
    reachable av (x ||| y) := by
  simpa only [BitVec.not_and, BitVec.not_not] using reachable_not (and_reach (holds_not hx) (holds_not hy))

private def bit (k : Fin 256) (z : W) : Bool := z[k.val]
private def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private theorem read_bit (w : List W) (i : ℕ) (k : Fin 256) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

def legal (g : Gate) : Prop := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def action (w : List W) (g : Gate) : W := match g.op with
  | .not => ~~~(g.inputs.head?.map (fun i => w.getD i 0)).getD 0
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) (~~~0)
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

set_option maxRecDepth 5000 in
theorem action_spec (w : List W) (g : Gate) (hg : legal g) (k : Fin 256) :
    step (w.map (bit k)) g = (w ++ [action w g]).map (bit k) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals have bit0 : (0 : W)[k.val] = false := by change (0#256)[k.val] = false; simp
  all_goals rcases hop with rfl|rfl|rfl <;>
    simp only [step, List.map_cons,List.map_nil,read_bit,List.map_append] <;>
    simp only [action, GateOp.eval, List.foldr_cons,List.foldr_nil,List.head?_cons,List.head?_nil,
      List.headD_cons,List.headD_nil,Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      List.all_cons,List.all_nil,List.any_cons,List.any_nil,List.map_cons,List.map_nil,id_eq,
      Bool.and_true,Bool.or_false, bit,BitVec.getElem_and,BitVec.getElem_or,BitVec.getElem_not,
      bit0,Bool.not_false]

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true
def binaryCost (gs : List Gate) := (gs.filter isBinary).length

theorem available_read {av : Finset W} {w : List W} (hw : ∀ u ∈ w, holds av u) (i : ℕ) :
    holds av (w.getD i 0) := by
  by_cases h : i < w.length
  · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt h)]
    exact .inl rfl

set_option maxRecDepth 5000 in
theorem gate_reach (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (g : Gate) (hg : legal g) :
    if isBinary g then reachable av (action w g) else holds av (action w g) := by
  obtain ⟨op,args⟩ := g
  obtain ⟨hop,cap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at cap
  rcases args with _|⟨i,_|⟨j,_|⟨u,tail⟩⟩⟩ <;> simp at cap
  all_goals rcases hop with rfl|rfl|rfl <;> simp only [isBinary,Bool.false_eq_true,ite_false,ite_true,
    action,List.head?_nil,List.head?_cons,List.map_nil,List.map_cons,List.foldr_nil,List.foldr_cons,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
    show ∀ x : W, x ||| (0 : W) = x from fun x => BitVec.or_zero,
    show ∀ x : W, x &&& ~~~0 = x from fun x => BitVec.and_allOnes]
  all_goals first
    | exact .inl (.inl rfl)
    | exact .inl (.inr (.inl rfl))
    | exact .inr (.inl rfl)
    | exact .inl (available_read hw _)
    | exact holds_not (available_read hw _)
    | exact and_reach (available_read hw _) (available_read hw _)
    | exact or_reach (available_read hw _) (available_read hw _)

set_option maxRecDepth 4000 in
theorem compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : ∀ u ∈ w, holds av u)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k (~~~goal)) :
    ∃ t, (t = goal ∨ t = ~~~goal) ∧ build basicOps t (binaryCost gs) av := by
  induction gs generalizing w av with
  | nil =>
    have hv : w.getD out 0 = ~~~goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have h := hv ▸ available_read hw out
    rcases h with zero|ones|⟨t,ht,eq|eq⟩
    · exact False.elim ((by decide : ~~~goal ≠ 0) zero)
    · exact False.elim ((by decide : ~~~goal ≠ ~~~0) ones)
    · exact ⟨t, .inr eq.symm, ht⟩
    · exact ⟨t, .inl (by simpa only [BitVec.not_not] using congrArg (fun w : W => ~~~w) eq.symm), ht⟩
  | cons g gs ih =>
    let z := action w g
    have stepOK := action_spec w g (hg g (by simp))
    have nextEval : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k (~~~goal) := by
      intro k; simpa only [List.foldl_cons, stepOK] using he k
    have tail := ih (fun t ht => hg t (by simp [ht])) (w ++ [z])
    have cont (A : Finset W) (hold : ∀ u ∈ w, holds A u) (new : holds A z) :=
      tail A (by
        intro u hu
        rcases List.mem_append.mp hu with hu|hu
        · exact hold u hu
        · exact (List.mem_singleton.mp hu) ▸ new) nextEval
    have stepClass := gate_reach w av hw g (hg g (by simp))
    cases neg : isBinary g
    · simp only [neg,Bool.false_eq_true,ite_false] at stepClass
      simpa [binaryCost,neg] using cont av hw stepClass
    · simp only [neg,ite_true] at stepClass
      have len : binaryCost (g::gs) = binaryCost gs+1 := by simp [binaryCost,neg]
      rw [len]
      rcases stepClass with existing|⟨a,ha,b,hb,ne,new,op,rep⟩
      · obtain ⟨t,ht,run⟩ := cont av hw existing
        exact ⟨t,ht,Or.inl run⟩
      · obtain ⟨t,ht,run⟩ := cont (insert new av) (fun u hu => holds_insert (hw u hu)) rep
        exact ⟨t,ht,Or.inr ⟨a,ha,b,hb,ne,new,op,run⟩⟩

def target (x : Fin 6 → Bool) : Bool :=
  Nat.testBit (3903383680 * 2 ^ 32 + 3901276160) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)

theorem bound_from_search (inputs : List W) (width : inputs.length = 6)
    (nd : inputs.Nodup) (reject : search 8 inputs = false)
    (sample : ∀ k : Fin 256,
      target (fun i => (inputs.getD i.val 0)[k.val]) = (~~~goal)[k.val])
    (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 6 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = target x) :
    8 < binaryCost gs := by
  by_contra! low
  have init : ∀ u ∈ inputs, holds inputs.toFinset u := by
    intro u hu
    exact .inr (.inr ⟨u, List.mem_toFinset.mpr hu, .inl rfl⟩)
  have evaluate (k : Fin 256) :
      (gs.foldl step (inputs.map (bit k))).getD o false = bit k (~~~goal) := by
    let x (i : Fin 6) : Bool := bit k (inputs.getD i.val 0)
    have same : List.ofFn x = inputs.map (bit k) := by
      apply List.ext_getElem
      · simp [width]
      · intro i hi hj
        have hlt : i < inputs.length := by simpa using hj
        simp only [List.getElem_ofFn, List.getElem_map, x, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hlt, Option.getD_some]
    change Circuit.eval ⟨gs,o⟩ (inputs.map (bit k)) = bit k (~~~goal)
    rw [← same, he]
    exact sample k
  obtain ⟨t, ht, run⟩ := compile gs o hg inputs inputs.toFinset init evaluate
  have lift {a b : ℕ} (h : a ≤ b) (hr : build basicOps t a inputs.toFinset) :
      build basicOps t b inputs.toFinset := by
    induction h with
    | refl => exact hr
    | step _ ih => exact Or.inl ih
  exact Bool.noConfusion (reject.symm.trans (search_complete ht 8 inputs nd (lift low run)))

def rows : List W :=
  [(0x20a761ddc3b6f84a#64 ++ 0x1020a761ddc3b6f8#64 ++ 0x71ffe3ffc7fff8eb#64 ++ 0x7b71ffe3ffc7fff8#64 : BitVec 256),
   (0x1650ac2ed85b5b20#64 ++ 0x081650ac2ed85b5b#64 ++ 0xfe70fc3ff87ffffc#64 ++ 0xbdfe70fc3ff87fff#64 : BitVec 256),
   (0x4b1b16c36d8e2d18#64 ++ 0x844b1b16c36d8e2d#64 ++ 0xff9f1fc3ff8e3fbf#64 ++ 0xdfff9f1fc3ff8e3f#64 : BitVec 256),
   (0xfde01b7436f03606#64 ++ 0x42fde01b7436f036#64 ++ 0xffe01ffc3ff03f3e#64 ++ 0xeeffe01ffc3ff03f#64 : BitVec 256),
   (0xdffdc0003f6d8001#64 ++ 0xc1dffdc0003f6d80#64 ++ 0x5fffe0003fffc0cf#64 ++ 0x0f5fffe0003fffc0#64 : BitVec 256),
   (0xaffeffbb80000000#64 ++ 0x3faffeffbb800000#64 ++ 0x6fffffffc000000f#64 ++ 0xf06fffffffc00000#64 : BitVec 256)]

def witness : Circuit :=
  ⟨[⟨.and, [0, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [10, 14]⟩], 15⟩

def mkw (a b c d : BitVec 64) : W := a ++ b ++ c ++ d

def z0 : W := mkw 0x1650ac2ed85b5b20 0x081650ac2ed85b5b 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z1 : W := mkw 0x20a761ddc3b6f84a 0x1020a761ddc3b6f8 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z2 : W := mkw 0x4b1b16c36d8e2d18 0x844b1b16c36d8e2d 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z3 : W := mkw 0xaffeffbb80000000 0x3faffeffbb800000 0x6fffffffc000000f 0xf06fffffffc00000

def z4 : W := mkw 0xdffdc0003f6d8001 0xc1dffdc0003f6d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z5 : W := mkw 0xe9a0135026a02406 0x42e9a0135026a024 0xff801fc03f803f3e 0xceff801fc03f803f

def z6 : W := mkw 0xfde01b7436f03606 0x42fde01b7436f036 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z7 : W := mkw 0x4900124024802400 0x0049001240248024 0x018003c007800002 0x42018003c0078000

def z8 : W := mkw 0x00a5400003248000 0x0000a54000032480 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z9 : W := mkw 0xc9ad400027248001 0xc1c9ad4000272480 0x018f000007800003 0x02018f0000078000

def z10 : W := mkw 0xa4e6e9b980000000 0x3ba4e6e9b9800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z11 : W := mkw 0x500100447ffff84b 0xc0500100447ffff8 0x100000003ffff8e0 0x0f100000003ffff8

def z12 : W := mkw 0x200221ddc092784a 0x10200221ddc09278 0x200003ffc0003820 0x70200003ffc00038

def z13 : W := mkw 0x94e4c00012618001 0x4194e4c000126180 0x0060e0000071c040 0x000060e0000071c0

def z14 : W := mkw 0x0b1a168300000000 0x040b1a1683000000 0x6f9f1fc3c000000f 0xd06f9f1fc3c00000

def z15 : W := mkw 0x5000004436f03606 0x405000004436f036 0x900000003ff03f30 0x0e900000003ff03f

def z16 : W := mkw 0x2b1a3fbb80000000 0x3e2b1a3fbb800000 0x6f9f1fffc000000f 0xf06f9f1fffc00000

def z17 : W := mkw 0x20023fbb80000000 0x3e20023fbb800000 0x20001fffc0000000 0xf020001fffc00000

def z18 : W := mkw 0x500100003f6d8001 0xc0500100003f6d80 0x100000003fffc0c0 0x0f100000003fffc0

def z19 : W := mkw 0x20a5415403b4b002 0x0020a5415403b4b0 0x71ffe3fc07fff8eb 0x6b71ffe3fc07fff8

def z20 : W := mkw 0x20a741d543b6f84a 0x1020a741d543b6f8 0x118f03c007fff8e3 0x4b118f03c007fff8

def z21 : W := mkw 0xcbbdc0002f2d8001 0xc1cbbdc0002f2d80 0x019fe000078fc0c3 0x03019fe000078fc0

def z22 : W := mkw 0x1440082410501200 0x0014400824105012 0xfe601c3c38703f3c 0xacfe601c3c38703f

def z23 : W := mkw 0xfff0bf7efefb7f26 0x4afff0bf7efefb7f 0xfff0fffffffffffe 0xfffff0ffffffffff

def z24 : W := mkw 0x000300c141862808 0x00000300c1418628 0x719f03c3c78e38ab 0x5b719f03c3c78e38

def z25 : W := mkw 0x20a6619980000000 0x1020a66199800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z26 : W := mkw 0x36f7edffdbfffb6a 0x1836f7edffdbfffb 0xffffffffffffffff 0xffffffffffffffff

def z27 : W := mkw 0x16f5c0001b6d8000 0x0016f5c0001b6d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z28 : W := mkw 0xc908000024000001 0xc1c9080000240000 0x0000000000000000 0x0000000000000000

def z29 : W := mkw 0xaffeffbbc80a0900 0x3faffeffbbc80a09 0xfffffffff80e3fbf 0xfdfffffffff80e3f

def z30 : W := mkw 0x1440a82c90515220 0x081440a82c905152 0x0060e03c0071c040 0x200060e03c0071c0

def z31 : W := mkw 0xdf589e223c490001 0xefdf589e223c4900 0x0e001c0038000004 0x840e001c00380000

def z32 : W := mkw 0x021304c3498e2908 0x00021304c3498e29 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z33 : W := mkw 0x1000000018490320 0x0010000000184903 0x8000000038000710 0x0480000000380007

def z34 : W := mkw 0x10000004585b5b20 0x0010000004585b5b 0x90000000387ffff0 0x0d90000000387fff

def z35 : W := mkw 0xbffeffbfd85b5b20 0x3fbffeffbfd85b5b 0xfffffffff87fffff 0xfdfffffffff87fff

def z36 : W := mkw 0x400100446fbefd5a 0x80400100446fbefd 0x900000003ffffff0 0x0f900000003fffff

def z37 : W := mkw 0x6bbf77dfefbefd5a 0x946bbf77dfefbefd 0xffffffffffffffff 0xffffffffffffffff

def z38 : W := mkw 0xade01b7402b03002 0x02ade01b7402b030 0x7fe01ffc07f0382e 0xea7fe01ffc07f038

def z39 : W := mkw 0xfffffffffffe3f1e 0xfffffffffffffe3f 0xfffffffffffe3fbf 0xfffffffffffffe3f

def z40 : W := mkw 0x4900124024802400 0x0049001240248024 0xff801fc03f803f3e 0xceff801fc03f803f

def z41 : W := mkw 0xfffb1ff77ffe3f1e 0xc6fffb1ff77ffe3f 0xffff1ffffffe3fbf 0xffffff1ffffffe3f

def z42 : W := mkw 0x0210a40ac80b4920 0x080210a40ac80b49 0x0010e003c00fc0c0 0x110010e003c00fc0

def z43 : W := mkw 0xfffeffffb6f03606 0x7ffffeffffb6f036 0xfffffffffff03f3f 0xfefffffffffff03f

def z44 : W := mkw 0x521dc0003f6d8001 0xc1521dc0003f6d80 0x101fe0003fffc0c1 0x0f101fe0003fffc0

def z45 : W := mkw 0x1650ac2e90501200 0x081650ac2e905012 0xfe70fc3ff8703f3c 0xbcfe70fc3ff8703f

def z46 : W := mkw 0xffffffbbbf6d8001 0xffffffffbbbf6d80 0x7fffffffffffc0cf 0xff7fffffffffffc0

def z47 : W := mkw 0x8ffdc00003248000 0x018ffdc000032480 0x5fffe00007ffc0cf 0x0b5fffe00007ffc0

def z48 : W := mkw 0x2000015400903002 0x0020000154009030 0x200003fc00003820 0x60200003fc000038

def z49 : W := mkw 0x4b1912402d8c2400 0x804b1912402d8c24 0xff9f1fc03f8e3fbf 0xcfff9f1fc03f8e3f

def z50 : W := mkw 0x02bdc0000b2d8001 0x8102bdc0000b2d80 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z51 : W := mkw 0x69001b7424903606 0x0269001b74249036 0xff801ffc3f803f3e 0xeeff801ffc3f803f

def z52 : W := mkw 0x0210a40ac80b4920 0x080210a40ac80b49 0xfe10fc03f80ffffc 0x9dfe10fc03f80fff

def z53 : W := mkw 0x0650ac2ac80b4920 0x080650ac2ac80b49 0x6e70fc3fc00fc0cc 0xb16e70fc3fc00fc0

def z54 : W := mkw 0x4b1b36cfed9e7d18 0x844b1b36cfed9e7d 0xffffffffffffffff 0xffffffffffffffff

def z55 : W := mkw 0x0001004443b6f84a 0x000001004443b6f8 0x1000000007fff8e0 0x0b1000000007fff8

def z56 : W := mkw 0x16508c2218490320 0x0816508c22184903 0x8e001c0038000714 0x848e001c00380007

def z57 : W := mkw 0xbde01b3412701206 0x42bde01b34127012 0x6fe01ffc0070000e 0xe06fe01ffc007000

def z58 : W := mkw 0xbffeffbb98490320 0x3fbffeffbb984903 0xeffffffff800071f 0xf4effffffff80007

def z59 : W := mkw 0xafffffffc3b6f84a 0x3fafffffffc3b6f8 0x7fffffffc7fff8ef 0xfb7fffffffc7fff8

def z60 : W := mkw 0x00076089c106c848 0x1000076089c106c8 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z61 : W := mkw 0xe9af53d125842418 0xb7e9af53d1258424 0x018f03c007800003 0x42018f03c0078000

def z62 : W := mkw 0xa9ae739980000000 0x37a9ae7399800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z63 : W := mkw 0xa9ae539100000000 0x37a9ae5391000000 0x018f03c000000003 0x40018f03c0000000

def z64 : W := mkw 0x00022089c0024848 0x1000022089c00248 0x00000003c0000000 0x1000000003c00000

def z65 : W := mkw 0x12100406585b5b20 0x0012100406585b5b 0xfe101c03f87ffffc 0x9dfe101c03f87fff

def z66 : W := mkw 0x000b008101040018 0x84000b0081010400 0x000f000000000001 0x00000f0000000000

def z67 : W := mkw 0x1650800018490000 0x0016508000184900 0x5e70e000387fc0cc 0x0d5e70e000387fc0

def z68 : W := mkw 0x20a4611c8230d042 0x1020a4611c8230d0 0x0060e03c0071c040 0x200060e03c0071c0

def z69 : W := mkw 0x20a741d103a4a04a 0x1020a741d103a4a0 0x018f03c007800003 0x42018f03c0078000

def z70 : W := mkw 0xe9a0135026a02406 0x42e9a0135026a024 0x018003c007800002 0x42018003c0078000

def z71 : W := mkw 0xdffde82cbf7dd221 0xc9dffde82cbf7dd2 0x5fffe03c3fffc0cf 0x2f5fffe03c3fffc0

def z72 : W := mkw 0x2002219980000000 0x1020022199800000 0x200003ffc0000000 0x70200003ffc00000

def z73 : W := mkw 0xfde21ff776f23f1e 0x46fde21ff776f23f 0xffe01ffffff03f3e 0xfeffe01ffffff03f

def z74 : W := mkw 0x00002c2ec0125b20 0x0800002c2ec0125b 0xa0001c3fc0003f30 0xb0a0001c3fc0003f

def z75 : W := mkw 0xdffdec2eff7fdb21 0xc9dffdec2eff7fdb 0xfffffc3fffffffff 0xbffffffc3fffffff

def z76 : W := mkw 0x021dc000090d8001 0x81021dc000090d80 0x001fe000000fc0c1 0x01001fe000000fc0

def z77 : W := mkw 0xdd401a2034400604 0x42dd401a20344006 0x8e001c0038000714 0x848e001c00380007

def z78 : W := mkw 0x021ba48bc90f4938 0x8c021ba48bc90f49 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z79 : W := mkw 0x5f5bbeeffddf7f38 0x8c5f5bbeeffddf7f 0xffffffffffffffff 0xffffffffffffffff

def z80 : W := mkw 0xdffdc8243f7d9201 0xc1dffdc8243f7d92 0xfffffc3c3fffffff 0xaffffffc3c3fffff

def z81 : W := mkw 0x200201d10080204a 0x10200201d1008020 0x000003c000000000 0x40000003c0000000

def z82 : W := mkw 0xfffdc1543ffdb003 0xc1fffdc1543ffdb0 0x7fffe3fc3ffff8ef 0x6f7fffe3fc3ffff8

def z83 : W := mkw 0x00a4400000000000 0x0000a44000000000 0x41ffe0000000000b 0x0041ffe000000000

def z84 : W := mkw 0xafffffbb83248000 0x3fafffffbb832480 0x7fffffffc7ffc0cf 0xfb7fffffffc7ffc0

def z85 : W := mkw 0xffffe1ddfffff84b 0xd1ffffe1ddfffff8 0x7fffe3fffffff8ef 0x7f7fffe3fffffff8

def z86 : W := mkw 0x0650ac2ec0125b20 0x080650ac2ec0125b 0xee70fc3fc0003f3c 0xb0ee70fc3fc0003f

def z87 : W := mkw 0xa9af73ddc3b6f84a 0x37a9af73ddc3b6f8 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z88 : W := mkw 0xb4e0093412701206 0x42b4e00934127012 0x0060003c00700000 0x200060003c007000

def z89 : W := mkw 0x1650ac2a98490320 0x081650ac2a984903 0xee70fc3ff800071c 0xb4ee70fc3ff80007

def z90 : W := mkw 0x021ee48b80000000 0x3d021ee48b800000 0x001fe003c0000001 0x10001fe003c00000

def z91 : W := mkw 0x60a761ddefbefd5a 0x9060a761ddefbefd 0xf1ffe3fffffffffb 0x7ff1ffe3ffffffff

def z92 : W := mkw 0x4b1900406d8e2d18 0x804b1900406d8e2d 0xdf9f00003f8e3fbf 0x0fdf9f00003f8e3f

def z93 : W := mkw 0xdde0000036600000 0x40dde00000366000 0x5fe000003ff0000e 0x0e5fe000003ff000

def z94 : W := mkw 0x4001000027248001 0xc040010000272480 0x0000000007800000 0x0200000000078000

def z95 : W := mkw 0x1650ac2e90515220 0x081650ac2e905152 0x6e70fc3fc071c04c 0xb06e70fc3fc071c0

def z96 : W := mkw 0xdf581e223c480714 0xc6df581e223c4807 0x8e001c0038000714 0x848e001c00380007

def z97 : W := mkw 0x00a5404443b6f84a 0x0000a5404443b6f8 0x51ffe00007fff8eb 0x0b51ffe00007fff8

def z98 : W := mkw 0x5651ac2eff7fdb21 0xc85651ac2eff7fdb 0xfe70fc3ffffffffc 0xbffe70fc3fffffff

def z99 : W := mkw 0x22b7e5dfcbbff96a 0x1822b7e5dfcbbff9 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z100 : W := mkw 0xdd401a6436f03606 0x42dd401a6436f036 0x9e001c003ff03f34 0x8e9e001c003ff03f

def z101 : W := mkw 0xfff89f7636f03606 0x6ffff89f7636f036 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z102 : W := mkw 0x1440a82c90515220 0x081440a82c905152 0xfe60fc3c3871ff7c 0xacfe60fc3c3871ff

def z103 : W := mkw 0x490b12c125842418 0x84490b12c1258424 0x018f03c007800003 0x42018f03c0078000

def z104 : W := mkw 0x0650ac2a80000000 0x080650ac2a800000 0x6e70fc3fc000000c 0xb06e70fc3fc00000

def z105 : W := mkw 0xdffdc0047f7fdb21 0xc1dffdc0047f7fdb 0xdfffe0003fffffff 0x0fdfffe0003fffff

def z106 : W := mkw 0x000216c340822d18 0x04000216c340822d 0xa0001fc3c0003f30 0xd0a0001fc3c0003f

def z107 : W := mkw 0x1440800010410000 0x0014408000104100 0x0060e0000071c040 0x000060e0000071c0

def z108 : W := mkw 0x69a0135426b03402 0x0069a0135426b034 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z109 : W := mkw 0xdf5880003c490001 0xc1df5880003c4900 0x0e00000038000004 0x040e000000380000

def z110 : W := mkw 0xaf5abfbb80000000 0x3faf5abfbb800000 0x2e001fffc0000004 0xf02e001fffc00000

def z111 : W := mkw 0x490312c165862c08 0x00490312c165862c 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z112 : W := mkw 0xfde77bfdf7f6fe4e 0x52fde77bfdf7f6fe 0xffffffffffffffff 0xffffffffffffffff

def z113 : W := mkw 0x4b1900002d0c0000 0x804b1900002d0c00 0x5f9f00003f8e008f 0x0f5f9f00003f8e00

def z114 : W := mkw 0xdfffd6c37fefad19 0xc5dfffd6c37fefad 0xffffffc3ffffffff 0xdfffffffc3ffffff

def z115 : W := mkw 0x9f589e2218490320 0x2f9f589e22184903 0x8e001c0038000714 0x848e001c00380007

def z116 : W := mkw 0xfffddb743ffdb607 0xc3fffddb743ffdb6 0xfffffffc3fffffff 0xeffffffffc3fffff

def z117 : W := mkw 0x8f589e2200000000 0x2f8f589e22000000 0x0e001c0000000004 0x800e001c00000000

def z118 : W := mkw 0x0001000001040000 0x0000010000010400 0x519f0000078e008b 0x0b519f0000078e00

def z119 : W := mkw 0xdffdda203f6d8605 0xc3dffdda203f6d86 0xdffffc003fffc7df 0x8fdffffc003fffc7

def z120 : W := mkw 0x34e0097412f03202 0x0034e0097412f032 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z121 : W := mkw 0x0000200cc0125800 0x000000200cc01258 0x2000003fc0003820 0x302000003fc00038

def z122 : W := mkw 0x22b765dfcbbef94a 0x1022b765dfcbbef9 0xffffffffffffffff 0xffffffffffffffff

def z123 : W := mkw 0xdffdde223f6d8001 0xefdffdde223f6d80 0x5ffffc003fffc0cf 0x8f5ffffc003fffc0

def z124 : W := mkw 0x20a67fbb80000000 0x3e20a67fbb800000 0x61ffffffc000000b 0xf061ffffffc00000

def z125 : W := mkw 0xdffcc00036600000 0x41dffcc000366000 0x5fffe0003ff0000f 0x0e5fffe0003ff000

def z126 : W := mkw 0xffffd3913f6d8001 0xf7ffffd3913f6d80 0x5fffe3c03fffc0cf 0x4f5fffe3c03fffc0

def z127 : W := mkw 0xfde03f7ef6f27f26 0x4afde03f7ef6f27f 0xffe01ffffff03f3e 0xfeffe01ffffff03f

def z128 : W := mkw 0xaffefffbc0822d18 0x3faffefffbc0822d 0xefffffffc0003f3f 0xf0efffffffc0003f

def z129 : W := mkw 0xadee5bb100000000 0x37adee5bb1000000 0x6fef1ffc0000000f 0xe06fef1ffc000000

def z130 : W := mkw 0x4bbd40002f2c8000 0x804bbd40002f2c80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z131 : W := mkw 0x0000000000000000 0x0000000000000000 0x0000000000000000 0x0000000000000000

def z132 : W := mkw 0x36f0ad7edafb7b22 0x0836f0ad7edafb7b 0xfff0fffffffffffe 0xfffff0ffffffffff

def z133 : W := mkw 0x4909000025040000 0x8049090000250400 0x018f000007800003 0x02018f0000078000

def z134 : W := mkw 0x4b1816422c882510 0x844b1816422c8825 0xff801fc03f803f3e 0xceff801fc03f803f

def z135 : W := mkw 0x20a0011402301002 0x0020a00114023010 0x0060003c00700000 0x200060003c007000

def z136 : W := mkw 0x5001004477f6fe4e 0x405001004477f6fe 0x900000003ffffff0 0x0f900000003fffff

def z137 : W := mkw 0x021b0483490e0918 0x84021b0483490e09 0x001f0003c00e0081 0x11001f0003c00e00

def z138 : W := mkw 0x0000000000000000 0x0000000000000000 0x5070e000007fc0c8 0x095070e000007fc0

def z139 : W := mkw 0x0001004041862808 0x0000010040418628 0x10000000078e38a0 0x0b10000000078e38

def z140 : W := mkw 0x20001b7400903606 0x0220001b74009036 0xa0001ffc00003f30 0xe0a0001ffc00003f

def z141 : W := mkw 0x400100406d8e2d18 0x80400100406d8e2d 0x900000003f8e3fb0 0x0f900000003f8e3f

def z142 : W := mkw 0x22bee59b80000000 0x3d22bee59b800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z143 : W := mkw 0x0210040208080100 0x0002100402080801 0x8e001c0038000714 0x848e001c00380007

def z144 : W := mkw 0x090a128100000000 0x04090a1281000000 0x018f03c000000003 0x40018f03c0000000

def z145 : W := mkw 0x0000160200000510 0x0400001602000005 0x80001c0000000710 0x8080001c00000007

def z146 : W := mkw 0xa4e4e93880000000 0x3ba4e4e938800000 0x0060e03c00000000 0x200060e03c000000

def z147 : W := mkw 0x69a773dde7b6fc4a 0x1069a773dde7b6fc 0xffffffffffffffff 0xffffffffffffffff

def z148 : W := mkw 0x0000200cc0125800 0x000000200cc01258 0x7070e03fc07ff8e8 0x397070e03fc07ff8

def z149 : W := mkw 0xfff09b743ef93606 0x42fff09b743ef936 0xfff0fffc3ffffffe 0xeffff0fffc3fffff

def z150 : W := mkw 0x021216c3488a2d18 0x04021216c3488a2d 0xfe101fc3f80e3fbc 0xddfe101fc3f80e3f

def z151 : W := mkw 0xaffeffbbc80b4920 0x3faffeffbbc80b49 0x6fffffffc00fc0cf 0xf16fffffffc00fc0

def z152 : W := mkw 0xffff7ffffffeff5e 0xd6ffff7ffffffeff 0xffffffffffffffff 0xffffffffffffffff

def z153 : W := mkw 0xa4e6ffbb80000000 0x3fa4e6ffbb800000 0x2060ffffc0000000 0xf02060ffffc00000

def z154 : W := mkw 0x000760cdc3b6f84a 0x10000760cdc3b6f8 0x101fe003c7fff8e1 0x1b101fe003c7fff8

def z155 : W := mkw 0xfde23bfdf6f27e4e 0x52fde23bfdf6f27e 0xffe01ffffff03f3e 0xfeffe01ffffff03f

def z156 : W := mkw 0xeffffffbed8e2d18 0xbfeffffffbed8e2d 0xffffffffff8e3fbf 0xffffffffffff8e3f

def z157 : W := mkw 0x0004c00000018001 0x010004c000000180 0x0000e0000001c040 0x000000e0000001c0

def z158 : W := mkw 0xade01b3000000000 0x02ade01b30000000 0x6fe01ffc0000000e 0xe06fe01ffc000000

def z159 : W := mkw 0xade23fbb80000000 0x3eade23fbb800000 0x6fe01fffc000000e 0xf06fe01fffc00000

def z160 : W := mkw 0x565180003f6d8001 0xc0565180003f6d80 0x5e70e0003fffc0cc 0x0f5e70e0003fffc0

def z161 : W := mkw 0xfdee5bf536f03606 0x77fdee5bf536f036 0xffef1ffc3ff03f3f 0xeeffef1ffc3ff03f

def z162 : W := mkw 0xaffee19980000000 0x11affee199800000 0x6fffe3ffc000000f 0x706fffe3ffc00000

def z163 : W := mkw 0x00a740c143a6a808 0x0000a740c143a6a8 0x71ffe3c3c7fff8eb 0x5b71ffe3c3c7fff8

def z164 : W := mkw 0xbfffffffdbfffb6a 0x3fbfffffffdbfffb 0xffffffffffffffff 0xffffffffffffffff

def z165 : W := mkw 0xffffc1d13feda04b 0xd1ffffc1d13feda0 0x5fffe3c03fffc0cf 0x4f5fffe3c03fffc0

def z166 : W := mkw 0x0210240ec81a5900 0x000210240ec81a59 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z167 : W := mkw 0x69af53d127a4a45a 0x9469af53d127a4a4 0x018f03c007800003 0x42018f03c0078000

def z168 : W := mkw 0x8f58800000000000 0x018f588000000000 0x0e00000000000004 0x000e000000000000

def z169 : W := mkw 0xb4e4e93c92701206 0x7bb4e4e93c927012 0x0060e03c00700000 0x200060e03c007000

def z170 : W := mkw 0x4b1800002c080000 0x804b1800002c0800 0x0e00000038000004 0x040e000000380000

def z171 : W := mkw 0xfde01b3034400604 0x42fde01b30344006 0xefe01ffc3800071e 0xe4efe01ffc380007

def z172 : W := mkw 0xa4e0093000000000 0x02a4e00930000000 0x0060003c00000000 0x200060003c000000

def z173 : W := mkw 0xbff0bf3ed85b5b20 0x0abff0bf3ed85b5b 0xfff0fffff87ffffe 0xfdfff0fffff87fff

def z174 : W := mkw 0xdffdc0443ffdb607 0xc1dffdc0443ffdb6 0xdfffe0003fffffff 0x0fdfffe0003fffff

def z175 : W := mkw 0xdf5880003c490001 0xc1df5880003c4900 0x5e70e000387fc0cc 0x0d5e70e000387fc0

def z176 : W := mkw 0xaffffffbc1862808 0x3faffffffbc18628 0x7fffffffc78e38af 0xfb7fffffffc78e38

def z177 : W := mkw 0x4b1816022c080510 0x844b1816022c0805 0x8e001c0038000714 0x848e001c00380007

def z178 : W := mkw 0x00010000490e0918 0x8000010000490e09 0x00000000000e0080 0x0100000000000e00

def z179 : W := mkw 0x8ffed68300000000 0x058ffed683000000 0x6fffffc3c000000f 0xd06fffffc3c00000

def z180 : W := mkw 0x200321ddc3b6f84a 0x10200321ddc3b6f8 0x300003ffc7fff8e0 0x7b300003ffc7fff8

def z181 : W := mkw 0x421b04c36d8e2d18 0x84421b04c36d8e2d 0x901f0003ff8e3fb1 0x1f901f0003ff8e3f

def z182 : W := mkw 0xdf58ac2efc5b5b21 0xc9df58ac2efc5b5b 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z183 : W := mkw 0xfffffffbffefad19 0xfffffffffbffefad 0xffffffffffffffff 0xffffffffffffffff

def z184 : W := mkw 0x8ffdc000090d8001 0x818ffdc000090d80 0x4fffe000000fc0cf 0x014fffe000000fc0

def z185 : W := mkw 0xaffcdb3000000000 0x03affcdb30000000 0x6ffffffc0000000f 0xe06ffffffc000000

def z186 : W := mkw 0x96fdc0001b6d8001 0xc196fdc0001b6d80 0x007fe000007fc0c1 0x01007fe000007fc0

def z187 : W := mkw 0xfffeffbbb6600000 0x7ffffeffbbb66000 0x7ffffffffff0000f 0xfe7ffffffffff000

def z188 : W := mkw 0x20a77bfdc3b6fe4e 0x1220a77bfdc3b6fe 0xf1ffffffc7fffffb 0xfbf1ffffffc7ffff

def z189 : W := mkw 0x500000003c490001 0xc0500000003c4900 0x0000000038000000 0x0400000000380000

def z190 : W := mkw 0xaffeffffc092784a 0x3faffeffffc09278 0x6fffffffc000382f 0xf06fffffffc00038

def z191 : W := mkw 0xfffa1ff736f03606 0x46fffa1ff736f036 0xffff1ffffff03f3f 0xfeffff1ffffff03f

def z192 : W := mkw 0x0210ac2ec81b5b20 0x080210ac2ec81b5b 0xa010fc3fc00ffff0 0xb1a010fc3fc00fff

def z193 : W := mkw 0x4b1b16c32d8c2518 0x844b1b16c32d8c25 0x8f8f1fc03f800717 0xc68f8f1fc03f8007

def z194 : W := mkw 0x69af73dde7b6fc5a 0x9469af73dde7b6fc 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z195 : W := mkw 0x94e5c00013658001 0x4194e5c000136580 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z196 : W := mkw 0x10002c2ed85b5b20 0x0810002c2ed85b5b 0xb0001c3ff87ffff0 0xbdb0001c3ff87fff

def z197 : W := mkw 0x20a76199c106c848 0x1020a76199c106c8 0x61ffe3ffc00fc0cb 0x7161ffe3ffc00fc0

def z198 : W := mkw 0xffffdff77fffbf1f 0xc7ffffdff77fffbf 0xffffffffffffffff 0xffffffffffffffff

def z199 : W := mkw 0xa4e4e93c8230d042 0x3ba4e4e93c8230d0 0x0060e03c0071c040 0x200060e03c0071c0

def z200 : W := mkw 0x20a0015402b03002 0x0020a0015402b030 0x71e003fc07f0382a 0x6a71e003fc07f038

def z201 : W := mkw 0x20a5611c8334d042 0x1020a5611c8334d0 0x51ffe03c07ffc0cb 0x2b51ffe03c07ffc0

def z202 : W := mkw 0x20a77fffc3b6f84a 0x3e20a77fffc3b6f8 0x71ffffffc7fff8eb 0xfb71ffffffc7fff8

def z203 : W := mkw 0x4b1b16c76fbefd5a 0x844b1b16c76fbefd 0xff9f1fc3ffffffff 0xdfff9f1fc3ffffff

def z204 : W := mkw 0xade4fb3880000000 0x3bade4fb38800000 0x6fe0fffc0000000e 0xe06fe0fffc000000

def z205 : W := mkw 0xfffddb303f6d8001 0xc3fffddb303f6d80 0x7ffffffc3fffc0cf 0xef7ffffffc3fffc0

def z206 : W := mkw 0x4b1a16832c080510 0x844b1a16832c0805 0xef9f1fc3f800071f 0xd4ef9f1fc3f80007

def z207 : W := mkw 0x20a6619d8230d042 0x1020a6619d8230d0 0x61ffe3ffc071c04b 0x7061ffe3ffc071c0

def z208 : W := mkw 0x1650a82c98595220 0x081650a82c985952 0x5e70e03c387fc0cc 0x2d5e70e03c387fc0

def z209 : W := mkw 0xabbe579300000000 0x37abbe5793000000 0x6f9f1fc3c000000f 0xd06f9f1fc3c00000

def z210 : W := mkw 0x0001204cc3b6f84a 0x000001204cc3b6f8 0x7070e03fc7fff8e8 0x3b7070e03fc7fff8

def z211 : W := mkw 0xcf5b9ee36d8e2d18 0xafcf5b9ee36d8e2d 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z212 : W := mkw 0x5f59ac2efd5f5b20 0x885f59ac2efd5f5b 0xfffffc3fffffffff 0xbffffffc3fffffff

def z213 : W := mkw 0x02100402480a0900 0x0002100402480a09 0xfe101c03f80e3fbc 0x9dfe101c03f80e3f

def z214 : W := mkw 0x5d401a6434d03600 0x005d401a6434d036 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z215 : W := mkw 0x20a761d9c3a6e84a 0x1020a761d9c3a6e8 0x019fe3c3c78fc0c3 0x53019fe3c3c78fc0

def z216 : W := mkw 0x8de0000000000000 0x008de00000000000 0x4fe000000000000e 0x004fe00000000000

def z217 : W := mkw 0xdde100003f6d8001 0xc0dde100003f6d80 0x5fe000003fffc0ce 0x0f5fe000003fffc0

def z218 : W := mkw 0x000d400001048001 0x81000d4000010480 0x000f000000000001 0x00000f0000000000

def z219 : W := mkw 0x20a4611880000000 0x1020a46118800000 0x0060e03c00000000 0x200060e03c000000

def z220 : W := mkw 0x2000211c80105042 0x102000211c801050 0x0000003c00000000 0x200000003c000000

def z221 : W := mkw 0x5651ac6efddf7f38 0x885651ac6efddf7f 0xfe70fc3ffffffffc 0xbffe70fc3fffffff

def z222 : W := mkw 0x94e0000012600000 0x4094e00000126000 0x0060000000700000 0x0000600000007000

def z223 : W := mkw 0xcfffd6c36d8e2d18 0x85cfffd6c36d8e2d 0xffffffc3ff8e3fbf 0xdfffffffc3ff8e3f

def z224 : W := mkw 0x20a761d983a4a04a 0x1020a761d983a4a0 0x61ffe3ffc780000b 0x7261ffe3ffc78000

def z225 : W := mkw 0xa9a0131000000000 0x02a9a01310000000 0x018003c000000002 0x40018003c0000000

def z226 : W := mkw 0x4000004024802400 0x0040000040248024 0x900000003f803f30 0x0e900000003f803f

def z227 : W := mkw 0xa6feedbb80000000 0x3fa6feedbb800000 0x007fe03fc0000001 0x30007fe03fc00000

def z228 : W := mkw 0x8ffcc00000000000 0x018ffcc000000000 0x4fffe0000000000f 0x004fffe000000000

def z229 : W := mkw 0x16508c26585b5b20 0x0816508c26585b5b 0x9e001c00387ffff4 0x8d9e001c00387fff

def z230 : W := mkw 0x00a5400003248000 0x0000a54000032480 0x018f000007800003 0x02018f0000078000

def z231 : W := mkw 0xcffdc0002d0c0000 0x81cffdc0002d0c00 0x5fffe0003f8e008f 0x0f5fffe0003f8e00

def z232 : W := mkw 0x1210a40ed85b5b20 0x081210a40ed85b5b 0x9010e003f87ffff0 0x1d9010e003f87fff

def z233 : W := mkw 0x1440082010400200 0x0014400820104002 0x8e001c0038000714 0x848e001c00380007

def z234 : W := mkw 0xdffcc0003e698001 0xc1dffcc0003e6980 0x0e60e0003871c044 0x040e60e0003871c0

def z235 : W := mkw 0x400316c36d8e2d18 0x84400316c36d8e2d 0xb0001fc3ff8e3fb0 0xdfb0001fc3ff8e3f

def z236 : W := mkw 0x4908120024000410 0x8449081200240004 0x0000000000000000 0x0000000000000000

def z237 : W := mkw 0xa6f4ed3a80000000 0x3ba6f4ed3a800000 0x6e70fc3fc000000c 0xb06e70fc3fc00000

def z238 : W := mkw 0xbffeffbb92618001 0x7fbffeffbb926180 0x6fffffffc071c04f 0xf06fffffffc071c0

def z239 : W := mkw 0x20a0011000000000 0x0020a00110000000 0x61e003fc0000000a 0x6061e003fc000000

def z240 : W := mkw 0xdffdc0447ffff84b 0xc1dffdc0447ffff8 0x5fffe0003ffff8ef 0x0f5fffe0003ffff8

def z241 : W := mkw 0x000000444092784a 0x0000000044409278 0x0000000000003820 0x0000000000000038

def z242 : W := mkw 0x4b1b16c36d8e2d18 0x844b1b16c36d8e2d 0x019f03c3c78e0083 0x53019f03c3c78e00

def z243 : W := mkw 0xdf589a203c490605 0xc3df589a203c4906 0x8e001c0038000714 0x848e001c00380007

def z244 : W := mkw 0xa0a4411000000000 0x33a0a44110000000 0x0000000000000000 0x0000000000000000

def z245 : W := mkw 0x5f589e223c490730 0x8c5f589e223c4907 0x8e001c0038000714 0x848e001c00380007

def z246 : W := mkw 0x20a0215cc2b27802 0x0020a0215cc2b278 0x71f0e3ffc7fff8ea 0x7b71f0e3ffc7fff8

def z247 : W := mkw 0xfde4db7436f1b607 0x43fde4db7436f1b6 0xffe0fffc3ff1ff7e 0xeeffe0fffc3ff1ff

def z248 : W := mkw 0xdffde40aff6fc921 0xc9dffde40aff6fc9 0x5fffe003ffffc0cf 0x1f5fffe003ffffc0

def z249 : W := mkw 0x00a4400002208000 0x0000a44000022080 0x0060e0000071c040 0x000060e0000071c0

def z250 : W := mkw 0xeffeffbbac080510 0xbfeffeffbbac0805 0xeffffffff800071f 0xf4effffffff80007

def z251 : W := mkw 0xffffe199bf6d8001 0xd1ffffe199bf6d80 0x7fffe3ffffffc0cf 0x7f7fffe3ffffffc0

def z252 : W := mkw 0x021fe48bc90e0918 0xbd021fe48bc90e09 0x001fe003c00e0081 0x11001fe003c00e00

def z253 : W := mkw 0xe9a753d127a4a44e 0x52e9a753d127a4a4 0x018f03c007800003 0x42018f03c0078000

def z254 : W := mkw 0x20a4611cc232d842 0x1020a4611cc232d8 0x7070e03fc07ff8e8 0x397070e03fc07ff8

def z255 : W := mkw 0xdffde00cff7fd801 0xc1dffde00cff7fd8 0x7fffe03ffffff8ef 0x3f7fffe03ffffff8

def z256 : W := mkw 0xfff0bf7eb6f03606 0x4afff0bf7eb6f036 0xfff0fffffff03f3e 0xfefff0fffffff03f

def z257 : W := mkw 0x4b1016426c8a2d00 0x004b1016426c8a2d 0xff901fc3ff8e3fbe 0xdfff901fc3ff8e3f

def z258 : W := mkw 0x50a540003f6d8001 0xc050a540003f6d80 0x51ffe0003fffc0cb 0x0f51ffe0003fffc0

def z259 : W := mkw 0x8ffee48b80000000 0x3d8ffee48b800000 0x4fffe003c000000f 0x104fffe003c00000

def z260 : W := mkw 0x34e4e93c9271d262 0x1834e4e93c9271d2 0x0060e03c0071c040 0x200060e03c0071c0

def z261 : W := mkw 0x5f58be2efc5b5f30 0x8c5f58be2efc5b5f 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z262 : W := mkw 0xf4e0097436f03606 0x42f4e0097436f036 0x9060003c3ff03f30 0x2e9060003c3ff03f

def z263 : W := mkw 0x500100447ffe3f1e 0xc0500100447ffe3f 0x900000003ffe3fb0 0x0f900000003ffe3f

def z264 : W := mkw 0x5f5980003d4d0000 0x805f5980003d4d00 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z265 : W := mkw 0xabbef79b80000000 0x3fabbef79b800000 0x019fe3c3c0000003 0x50019fe3c3c00000

def z266 : W := mkw 0xfffffbfdfffffe4f 0xd3fffffbfdfffffe 0xffffffffffffffff 0xffffffffffffffff

def z267 : W := mkw 0xaffce93880000000 0x3baffce938800000 0x4fffe03c0000000f 0x204fffe03c000000

def z268 : W := mkw 0xf9a0135436f03606 0x42f9a0135436f036 0x918003c03ff03f32 0x4e918003c03ff03f

def z269 : W := mkw 0x0007608dc116d848 0x100007608dc116d8 0x707fe03fc07ff8e9 0x39707fe03fc07ff8

def z270 : W := mkw 0xc9ad400027248001 0xc1c9ad4000272480 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z271 : W := mkw 0xe9a01b7426b03606 0x42e9a01b7426b036 0xa1801ffc07803f32 0xe2a1801ffc07803f

def z272 : W := mkw 0xeffefffba6a02406 0x7feffefffba6a024 0x6fffffffc780000f 0xf26fffffffc78000

def z273 : W := mkw 0x6bbf77dbed8e2d18 0x946bbf77dbed8e2d 0xffffffffff8e3fbf 0xffffffffffff8e3f

def z274 : W := mkw 0x20a6419100000000 0x1020a64191000000 0x018f03c000000003 0x40018f03c0000000

def z275 : W := mkw 0xe9af41d127a4a04b 0xd1e9af41d127a4a0 0x018f03c007800003 0x42018f03c0078000

def z276 : W := mkw 0x0210a40ec81b5920 0x080210a40ec81b59 0x7070e03fc07ff8e8 0x397070e03fc07ff8

def z277 : W := mkw 0x5f5b96c37dcf2d18 0x845f5b96c37dcf2d 0xffffffc3ffffffff 0xdfffffffc3ffffff

def z278 : W := mkw 0x00001e2200000000 0x2e00001e22000000 0x00001c0000000000 0x8000001c00000000

def z279 : W := mkw 0x021fe48bc106c848 0x3d021fe48bc106c8 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z280 : W := mkw 0x421104426d8e2d18 0x80421104426d8e2d 0xfe101c03ff8e3fbc 0x9ffe101c03ff8e3f

def z281 : W := mkw 0x5f5b1ee77dde3f18 0x845f5b1ee77dde3f 0xffff1ffffffe3fbf 0xffffff1ffffffe3f

def z282 : W := mkw 0x000200c140822808 0x00000200c1408228 0x200003c3c0003820 0x50200003c3c00038

def z283 : W := mkw 0xfde11b7477f6fe4e 0x42fde11b7477f6fe 0xffe01ffc3ffffffe 0xefffe01ffc3fffff

def z284 : W := mkw 0xfffeffbbb4400604 0x7ffffeffbbb44006 0xeffffffff800071f 0xf4effffffff80007

def z285 : W := mkw 0xade01b7400903606 0x02ade01b74009036 0xefe01ffc00003f3e 0xe0efe01ffc00003f

def z286 : W := mkw 0x20022dffc0927b6a 0x1820022dffc0927b 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z287 : W := mkw 0xfde0093436701206 0x42fde00934367012 0x5fe0003c3ff0000e 0x2e5fe0003c3ff000

def z288 : W := mkw 0xaff89f3200000000 0x2faff89f32000000 0x6fe01ffc0000000e 0xe06fe01ffc000000

def z289 : W := mkw 0x0000040240020900 0x0000000402400209 0xa0001c03c0003f30 0x90a0001c03c0003f

def z290 : W := mkw 0x20021ff740923f1e 0x0620021ff740923f 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z291 : W := mkw 0x20a741d103a4a04a 0x1020a741d103a4a0 0x51ffe3c007ffc0cb 0x4b51ffe3c007ffc0

def z292 : W := mkw 0xfde31bf577f63e0e 0x42fde31bf577f63e 0xffff1ffffffe3fbf 0xffffff1ffffffe3f

def z293 : W := mkw 0xefffffffefbefd5a 0xbfefffffffefbefd 0xffffffffffffffff 0xffffffffffffffff

def z294 : W := mkw 0xdffdcc223f6d8321 0xc9dffdcc223f6d83 0xdffffc003fffc7df 0x8fdffffc003fffc7

def z295 : W := mkw 0x4001004025842418 0x8040010040258424 0x0000000007800000 0x0200000000078000

def z296 : W := mkw 0x30a761dddbfffb6a 0x1030a761dddbfffb 0xf1ffe3fffffffffb 0x7ff1ffe3ffffffff

def z297 : W := mkw 0x4b1b12c12d8c2418 0x844b1b12c12d8c24 0x5f9f03c03f8e008f 0x4f5f9f03c03f8e00

def z298 : W := mkw 0x4900120024000400 0x0049001200240004 0x8e001c0038000714 0x848e001c00380007

def z299 : W := mkw 0x1651ac6edbfffb6a 0x081651ac6edbfffb 0xfe70fc3ffffffffc 0xbffe70fc3fffffff

def z300 : W := mkw 0x1000000412701206 0x4010000004127012 0x0000000000700000 0x0000000000007000

def z301 : W := mkw 0x20a301d543b6380a 0x0020a301d543b638 0x71ff03ffc7fe38ab 0x7b71ff03ffc7fe38

def z302 : W := mkw 0xeffefffba4802400 0x3feffefffba48024 0xffffffffff803f3f 0xfeffffffffff803f

def z303 : W := mkw 0x0650800000000000 0x0006508000000000 0x4e70e0000000000c 0x004e70e000000000

def z304 : W := mkw 0xfde67bfdb6f03606 0x52fde67bfdb6f036 0xfffffffffff03f3f 0xfefffffffffff03f

def z305 : W := mkw 0x1650ac2ed85b5b20 0x081650ac2ed85b5b 0xae001c3ff8003f34 0xb4ae001c3ff8003f

def z306 : W := mkw 0x000e408100000000 0x35000e4081000000 0x000f000000000001 0x00000f0000000000

def z307 : W := mkw 0x1440000010400000 0x0014400000104000 0x5e6000003870000c 0x0c5e600000387000

def z308 : W := mkw 0xefffffbba7248001 0xffefffffbba72480 0x6fffffffc780000f 0xf26fffffffc78000

def z309 : W := mkw 0x2bbf77dfc3b6f84a 0x142bbf77dfc3b6f8 0x7fffffffc7fff8ef 0xfb7fffffffc7fff8

def z310 : W := mkw 0x20a1015443b6f84a 0x0020a1015443b6f8 0x71e003fc07fff8ea 0x6b71e003fc07fff8

def z311 : W := mkw 0x021b0483490e0918 0x84021b0483490e09 0xfe1f1c03f80e3fbd 0x9dfe1f1c03f80e3f

def z312 : W := mkw 0xdffdd6023f6d8511 0xc5dffdd6023f6d85 0xdffffc003fffc7df 0x8fdffffc003fffc7

def z313 : W := mkw 0x4b1916426d8e2d18 0x844b1916426d8e2d 0x9e001c003f8e3fb4 0x8f9e001c003f8e3f

def z314 : W := mkw 0x4b1f76cbed8eed58 0x944b1f76cbed8eed 0xff9fffc3ff8fffff 0xdfff9fffc3ff8fff

def z315 : W := mkw 0xdfffc4837f6f8919 0xc5dfffc4837f6f89 0x5fffe003ffffc0cf 0x1f5fffe003ffffc0

def z316 : W := mkw 0xfff01f767efa3f06 0x42fff01f767efa3f 0xfff01ffffffe3fbe 0xfffff01ffffffe3f

def z317 : W := mkw 0x4b1b16832d0c0000 0x844b1b16832d0c00 0x7f9f1fc3ff8e008f 0xdf7f9f1fc3ff8e00

def z318 : W := mkw 0x20a741d143a6a84a 0x1020a741d143a6a8 0x719f03c3c78e38ab 0x5b719f03c3c78e38

def z319 : W := mkw 0x200237dfc0927d5a 0x14200237dfc0927d 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z320 : W := mkw 0x20a01b7402b03606 0x0220a01b7402b036 0xf1e01ffc07f03f3a 0xeaf1e01ffc07f03f

def z321 : W := mkw 0x20023bfdc0927e4e 0x1220023bfdc0927e 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z322 : W := mkw 0xdff880003e690001 0xc1dff880003e6900 0x5fe000003ff0000e 0x0e5fe000003ff000

def z323 : W := mkw 0xcf589e222c080510 0xafcf589e222c0805 0x8e001c0038000714 0x848e001c00380007

def z324 : W := mkw 0xede01b7024802400 0x02ede01b70248024 0xffe01ffc3f803f3e 0xeeffe01ffc3f803f

def z325 : W := mkw 0x0b1a16c340822d18 0x040b1a16c340822d 0xef9f1fc3c0003f3f 0xd0ef9f1fc3c0003f

def z326 : W := mkw 0x0000004000802000 0x0000000040008020 0x718003c00780382a 0x4a718003c0078038

def z327 : W := mkw 0x20023fffc092784a 0x3e20023fffc09278 0x20001fffc0003820 0xf020001fffc00038

def z328 : W := mkw 0x0000000040020800 0x0000000000400208 0x70100003c00e38a8 0x1970100003c00e38

def z329 : W := mkw 0x500100047f7fdb21 0xc0500100047f7fdb 0x900000003ffffff0 0x0f900000003fffff

def z330 : W := mkw 0x4b1904026d0e0900 0x804b1904026d0e09 0xff9f1c03ff8e3fbf 0x9fff9f1c03ff8e3f

def z331 : W := mkw 0x0900120000000000 0x0009001200000000 0x6f801fc00000000e 0xc06f801fc0000000

def z332 : W := mkw 0x7fffffffffffff7a 0x9c7fffffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z333 : W := mkw 0x4b1b3eefed9e7f38 0x8c4b1b3eefed9e7f 0xff9f1fffff8e3fbf 0xffff9f1fffff8e3f

def z334 : W := mkw 0x0002008100000000 0x0000020081000000 0x619f03c3c000000b 0x50619f03c3c00000

def z335 : W := mkw 0xeffb1ff36d8e2d18 0x86effb1ff36d8e2d 0xffff1fffff8e3fbf 0xffffff1fffff8e3f

def z336 : W := mkw 0xdf509e223c490724 0x4adf509e223c4907 0x8e001c0038000714 0x848e001c00380007

def z337 : W := mkw 0x9440800010410001 0x4194408000104100 0x0000000000000000 0x0000000000000000

def z338 : W := mkw 0x0001000003248000 0x0000010000032480 0x1000000007ffc0c0 0x0b1000000007ffc0

def z339 : W := mkw 0x16508402584b0900 0x0016508402584b09 0xfe70fc03f87ffffc 0x9dfe70fc03f87fff

def z340 : W := mkw 0x100100445bfffb6a 0x00100100445bfffb 0x900000003ffffff0 0x0f900000003fffff

def z341 : W := mkw 0x8f58be2a80000000 0x2f8f58be2a800000 0x6e70fc3fc000000c 0xb06e70fc3fc00000

def z342 : W := mkw 0x0005400001048000 0x0000054000010480 0x001fe000000fc0c1 0x01001fe000000fc0

def z343 : W := mkw 0x26f7edffc3b6f84a 0x1826f7edffc3b6f8 0x7fffffffc7fff8ef 0xfb7fffffffc7fff8

def z344 : W := mkw 0xfffeffbbbc490001 0xfffffeffbbbc4900 0x6ffffffff800000f 0xf46ffffffff80000

def z345 : W := mkw 0x165eecafd85b5b20 0x3d165eecafd85b5b 0xfe7ffc3ff87ffffd 0xbdfe7ffc3ff87fff

def z346 : W := mkw 0xaffcff3a80000000 0x3faffcff3a800000 0x0e60fc3c00000004 0xa00e60fc3c000000

def z347 : W := mkw 0x0000282c80105220 0x080000282c801052 0x0000003c00000000 0x200000003c000000

def z348 : W := mkw 0xfd401b7434d03606 0x42fd401b7434d036 0xae001ffc38003f34 0xe4ae001ffc38003f

def z349 : W := mkw 0x0b18000000000000 0x000b180000000000 0x4f9f00000000000f 0x004f9f0000000000

def z350 : W := mkw 0xe9a0135426b03406 0x42e9a0135426b034 0x71e003fc07f0382a 0x6a71e003fc07f038

def z351 : W := mkw 0x00023eefc0927f38 0x0c00023eefc0927f 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z352 : W := mkw 0x8f5a9ea300000000 0x2f8f5a9ea3000000 0x6f9f1fc3c000000f 0xd06f9f1fc3c00000

def z353 : W := mkw 0x6bbb17d76fbe3d1a 0x846bbb17d76fbe3d 0xffff1ffffffe3fbf 0xffffff1ffffffe3f

def z354 : W := mkw 0x1440282cd0525a00 0x001440282cd0525a 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z355 : W := mkw 0x20a761d9c1862808 0x1020a761d9c18628 0x71ffe3ffc78e38ab 0x7b71ffe3ffc78e38

def z356 : W := mkw 0xdde01a2036600604 0x42dde01a20366006 0xdfe01c003ff0071e 0x8edfe01c003ff007

def z357 : W := mkw 0xaffeffff80903606 0x3faffeffff809036 0xefffffffc0003f3f 0xf0efffffffc0003f

def z358 : W := mkw 0xaffedfb300000000 0x3faffedfb3000000 0x0f8f1fc000000007 0xc00f8f1fc0000000

def z359 : W := mkw 0x0b1a1683480a0900 0x040b1a1683480a09 0xff9f1fc3f80e3fbf 0xddff9f1fc3f80e3f

def z360 : W := mkw 0x1650ac2e98595320 0x081650ac2e985953 0x8e60fc3c3871c754 0xa48e60fc3c3871c7

def z361 : W := mkw 0x4b1916022d0c0510 0x844b1916022d0c05 0xdf9f1c003f8e079f 0x8fdf9f1c003f8e07

def z362 : W := mkw 0x00010000090d8001 0x8000010000090d80 0x00000000000fc0c0 0x0100000000000fc0

def z363 : W := mkw 0x4000004026a02406 0x404000004026a024 0x0000000007800000 0x0200000000078000

def z364 : W := mkw 0x96f4ec2eda7bdb21 0x4996f4ec2eda7bdb 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z365 : W := mkw 0x490b16c365862d18 0x84490b16c365862d 0xa18f1fc3c7803f33 0xd2a18f1fc3c7803f

def z366 : W := mkw 0x9f58be2ed85b5b20 0x2f9f58be2ed85b5b 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z367 : W := mkw 0x6b1b37dfed9e7d5a 0x946b1b37dfed9e7d 0xff9f1fffff8e3fbf 0xffff9f1fffff8e3f

def z368 : W := mkw 0x4900000024000000 0x0049000000240000 0x5f8000003f80000e 0x0e5f8000003f8000

def z369 : W := mkw 0x0000000440125800 0x0000000004401258 0x10000000007ff8e0 0x0910000000007ff8

def z370 : W := mkw 0x36f7e1dddbfff84a 0x1036f7e1dddbfff8 0x7fffe3fffffff8ef 0x7f7fffe3fffffff8

def z371 : W := mkw 0x8d401a2000000000 0x028d401a20000000 0x0e001c0000000004 0x800e001c00000000

def z372 : W := mkw 0x00a0000002200000 0x0000a00000022000 0x51e0000007f0000a 0x0a51e0000007f000

def z373 : W := mkw 0xfffde938bf6d8001 0xfbfffde938bf6d80 0x5fffe03c3fffc0cf 0x2f5fffe03c3fffc0

def z374 : W := mkw 0x8440882000000000 0x2b84408820000000 0x0000000000000000 0x0000000000000000

def z375 : W := mkw 0x16508c2218490320 0x0816508c22184903 0xde70fc00387fc7dc 0x8dde70fc00387fc7

def z376 : W := mkw 0x20a4615c82b0f042 0x1020a4615c82b0f0 0x71e0e3fc07f1f86a 0x6a71e0e3fc07f1f8

def z377 : W := mkw 0x70a761ddf7f6fe4e 0x5070a761ddf7f6fe 0xf1ffe3fffffffffb 0x7ff1ffe3ffffffff

def z378 : W := mkw 0x0001004003a4a04a 0x000001004003a4a0 0x0000000007800000 0x0200000000078000

def z379 : W := mkw 0x3652bfbfd85b5b20 0x3e3652bfbfd85b5b 0xfe70fffff87ffffc 0xfdfe70fffff87fff

def z380 : W := mkw 0x26f6edbb80000000 0x1826f6edbb800000 0x6fffffffc000000f 0xf06fffffffc00000

def z381 : W := mkw 0x0f5abeab80000000 0x0c0f5abeab800000 0x6fffffffc000000f 0xf06fffffffc00000

def z382 : W := mkw 0xebbb17d36fae2d1e 0xc6ebbb17d36fae2d 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z383 : W := mkw 0xadeefbb980000000 0x3fadeefbb9800000 0x01efe3fc00000003 0x6001efe3fc000000

def z384 : W := mkw 0xfffbbfffffff7f3e 0xcefffbbfffffff7f 0xffffffffffffffff 0xffffffffffffffff

def z385 : W := mkw 0x00a5600cc336d800 0x0000a5600cc336d8 0x71ffe03fc7fff8eb 0x3b71ffe03fc7fff8

def z386 : W := mkw 0x0000124000802400 0x0000001240008024 0xa0001fc000003f30 0xc0a0001fc000003f

def z387 : W := mkw 0xfffdc9343f7d9207 0xc3fffdc9343f7d92 0x5fffe03c3fffc0cf 0x2f5fffe03c3fffc0

def z388 : W := mkw 0x000320cdc1967808 0x00000320cdc19678 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z389 : W := mkw 0x5b1b16c77ddf7f38 0x845b1b16c77ddf7f 0xff9f1fc3ffffffff 0xdfff9f1fc3ffffff

def z390 : W := mkw 0x2002139100000000 0x3620021391000000 0x000003c000000000 0x40000003c0000000

def z391 : W := mkw 0x021f648bc90ec958 0x94021f648bc90ec9 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z392 : W := mkw 0xc9af52c127a4a419 0xc5c9af52c127a4a4 0x018f03c007800003 0x42018f03c0078000

def z393 : W := mkw 0x0440a82880000000 0x080440a828800000 0x0060e03c00000000 0x200060e03c000000

def z394 : W := mkw 0x0b1ef68b80000000 0x3d0b1ef68b800000 0x6f9fffc3c000000f 0xd06f9fffc3c00000

def z395 : W := mkw 0xfde11b743ffdb607 0xc2fde11b743ffdb6 0xffe01ffc3ffffffe 0xefffe01ffc3fffff

def z396 : W := mkw 0xfded5b7437f4b607 0xc3fded5b7437f4b6 0xffef1ffc3ff03f3f 0xeeffef1ffc3ff03f

def z397 : W := mkw 0x20a7619dc336d84a 0x1020a7619dc336d8 0x007fe03fc07fc0c1 0x31007fe03fc07fc0

def z398 : W := mkw 0x0217e48bc90fc968 0x180217e48bc90fc9 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z399 : W := mkw 0xdfffd6833f6d8001 0xc5dfffd6833f6d80 0x7fffffc3ffffc0cf 0xdf7fffffc3ffffc0

def z400 : W := mkw 0x84e4c00000000000 0x0184e4c000000000 0x0060e00000000000 0x000060e000000000

def z401 : W := mkw 0x1440082410501200 0x0014400824105012 0x0060003c00700000 0x200060003c007000

def z402 : W := mkw 0x2bbe779b80000000 0x142bbe779b800000 0x6fffffffc000000f 0xf06fffffffc00000

def z403 : W := mkw 0xdd401a6034c02604 0x42dd401a6034c026 0xff801fc03f803f3e 0xceff801fc03f803f

def z404 : W := mkw 0x4b1816026c0a0d10 0x844b1816026c0a0d 0xfe101c03f80e3fbc 0x9dfe101c03f80e3f

def z405 : W := mkw 0x4f5bbeebed8e2d18 0x8c4f5bbeebed8e2d 0xffffffffff8e3fbf 0xffffffffffff8e3f

def z406 : W := mkw 0x5b1b16c37fefad19 0xc45b1b16c37fefad 0xff9f1fc3ffffffff 0xdfff9f1fc3ffffff

def z407 : W := mkw 0x20023fff80903606 0x3e20023fff809036 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z408 : W := mkw 0x2000135000802406 0x0220001350008024 0x000003c000000000 0x40000003c0000000

def z409 : W := mkw 0x96f4c0001a698001 0x4196f4c0001a6980 0x5e70e000387fc0cc 0x0d5e70e000387fc0

def z410 : W := mkw 0x4b1a16c36c8a2d18 0x844b1a16c36c8a2d 0xae001fc3f8003f34 0xd4ae001fc3f8003f

def z411 : W := mkw 0x500100447ddf7f38 0x80500100447ddf7f 0x900000003ffffff0 0x0f900000003fffff

def z412 : W := mkw 0xdffdec2abf6d8001 0xc9dffdec2abf6d80 0x7ffffc3fffffc0cf 0xbf7ffffc3fffffc0

def z413 : W := mkw 0xdf5980003f6d8001 0xc1df5980003f6d80 0x1e0000003fffc0c4 0x0f1e0000003fffc0

def z414 : W := mkw 0x8f5efeab80000000 0x3f8f5efeab800000 0x0e1ffc03c0000005 0x900e1ffc03c00000

def z415 : W := mkw 0x8ffcec2a80000000 0x098ffcec2a800000 0x6ffffc3fc000000f 0xb06ffffc3fc00000

def z416 : W := mkw 0x0006608980000000 0x1000066089800000 0x001fe003c0000001 0x10001fe003c00000

def z417 : W := mkw 0x2000093400101206 0x0220000934001012 0x0000003c00000000 0x200000003c000000

def z418 : W := mkw 0xdfffd2c13feda419 0xc5dfffd2c13feda4 0x5fffe3c03fffc0cf 0x4f5fffe3c03fffc0

def z419 : W := mkw 0x9ffcc00012618001 0x419ffcc000126180 0x4fffe0000071c04f 0x004fffe0000071c0

def z420 : W := mkw 0x021cc00000000000 0x01021cc000000000 0x001fe00000000001 0x00001fe000000000

def z421 : W := mkw 0xe9ad535027a4a407 0xc3e9ad535027a4a4 0x018f03c007800003 0x42018f03c0078000

def z422 : W := mkw 0xfde4fb7cb6f03606 0x7bfde4fb7cb6f036 0xffe0fffc3ff03f3e 0xeeffe0fffc3ff03f

def z423 : W := mkw 0x021fe48b890d8001 0xbd021fe48b890d80 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z424 : W := mkw 0x221effbb80000000 0x3f221effbb800000 0x201fffffc0000001 0xf0201fffffc00000

def z425 : W := mkw 0x490b12c125842418 0x84490b12c1258424 0xff8f1fc03f803f3f 0xceff8f1fc03f803f

def z426 : W := mkw 0x16f5ec2edb7fdb20 0x0816f5ec2edb7fdb 0xfffffc3fffffffff 0xbffffffc3fffffff

def z427 : W := mkw 0x3652adffd8db7b6a 0x183652adffd8db7b 0xfe70fffff87ffffc 0xfdfe70fffff87fff

def z428 : W := mkw 0x20a7619983248000 0x1020a76199832480 0x71ffe3ffc7ffc0cb 0x7b71ffe3ffc7ffc0

def z429 : W := mkw 0x0007408101048048 0x1000074081010480 0x000f000000000001 0x00000f0000000000

def z430 : W := mkw 0x2652bfbb80000000 0x3e2652bfbb800000 0x6e70ffffc000000c 0xf06e70ffffc00000

def z431 : W := mkw 0x36f4ed3eda7bdb62 0x1836f4ed3eda7bdb 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z432 : W := mkw 0xafffffbbc90e0918 0xbfafffffbbc90e09 0x6fffffffc00e008f 0xf16fffffffc00e00

def z433 : W := mkw 0xade67bb980000000 0x12ade67bb9800000 0x6fffffffc000000f 0xf06fffffffc00000

def z434 : W := mkw 0x6b1b3ffbed8e2d18 0xbe6b1b3ffbed8e2d 0xff9f1fffff8e3fbf 0xffff9f1fffff8e3f

def z435 : W := mkw 0xdffdc4027f6f8901 0xc1dffdc4027f6f89 0xfffffc03ffffffff 0x9ffffffc03ffffff

def z436 : W := mkw 0xfde01b7036e02606 0x42fde01b7036e026 0x8f801fc03f800716 0xc68f801fc03f8007

def z437 : W := mkw 0x0210840208090120 0x0802108402080901 0x0000000000000000 0x0000000000000000

def z438 : W := mkw 0x34401b7410d03606 0x0234401b7410d036 0xfe601ffc38703f3c 0xecfe601ffc38703f

def z439 : W := mkw 0xdde0124036e02400 0x40dde0124036e024 0xffe01fc03ff03f3e 0xceffe01fc03ff03f

def z440 : W := mkw 0x20023fbfc0125b20 0x3e20023fbfc0125b 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z441 : W := mkw 0x0218800008090001 0x8102188000080900 0x0000000000000000 0x0000000000000000

def z442 : W := mkw 0xfffff7dffffffd5b 0xd5fffff7dffffffd 0xffffffffffffffff 0xffffffffffffffff

def z443 : W := mkw 0x20a76dffc3b6fb6a 0x1820a76dffc3b6fb 0xf1ffffffc7fffffb 0xfbf1ffffffc7ffff

def z444 : W := mkw 0x4b1b16836d0e0d18 0x844b1b16836d0e0d 0x8e1f1c03f80e0795 0x958e1f1c03f80e07

def z445 : W := mkw 0x9ffcec2ed85b5b20 0x099ffcec2ed85b5b 0xfffffc3ff87fffff 0xbdfffffc3ff87fff

def z446 : W := mkw 0x3650bf7ed8db7f26 0x0a3650bf7ed8db7f 0xfe70fffff87ffffc 0xfdfe70fffff87fff

def z447 : W := mkw 0xebbf57d36d8e2d18 0xb7ebbf57d36d8e2d 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z448 : W := mkw 0xfde23fffb6f03606 0x7efde23fffb6f036 0xffe01ffffff03f3e 0xfeffe01ffffff03f

def z449 : W := mkw 0x5650ac6efefb7f26 0x485650ac6efefb7f 0xfe70fc3ffffffffc 0xbffe70fc3fffffff

def z450 : W := mkw 0xbffeffbf90501200 0x3fbffeffbf905012 0xfffffffff8703f3f 0xfcfffffffff8703f

def z451 : W := mkw 0x0002168300000000 0x0400021683000000 0x20001fc3c0000000 0xd020001fc3c00000

def z452 : W := mkw 0xdffdc0407fefad19 0xc1dffdc0407fefad 0xdfffe0003fffffff 0x0fdfffe0003fffff

def z453 : W := mkw 0x0000200880000000 0x0000002008800000 0x6070e03fc0000008 0x306070e03fc00000

def z454 : W := mkw 0x490b12c165862c18 0x84490b12c165862c 0x719f03c3c78e38ab 0x5b719f03c3c78e38

def z455 : W := mkw 0x0440082000000000 0x0004400820000000 0x6e601c3c0000000c 0xa06e601c3c000000

def z456 : W := mkw 0x20003f7ec0927f26 0x0a20003f7ec0927f 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z457 : W := mkw 0x4b1ff6cbed8e2d18 0xbd4b1ff6cbed8e2d 0xff9fffc3ff8e3fbf 0xdfff9fffc3ff8e3f

def z458 : W := mkw 0xdffcc0003c490001 0xc1dffcc0003c4900 0x4fffe0003800000f 0x044fffe000380000

def z459 : W := mkw 0x165bacafd95f5b38 0x8c165bacafd95f5b 0xfe7ffc3ff87ffffd 0xbdfe7ffc3ff87fff

def z460 : W := mkw 0xfff89b743ef93607 0xc3fff89b743ef936 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z461 : W := mkw 0x20023ffbc0822d18 0x3e20023ffbc0822d 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z462 : W := mkw 0xdde4c00036618001 0x41dde4c000366180 0x5fe0e0003ff1c04e 0x0e5fe0e0003ff1c0

def z463 : W := mkw 0x000760c9c186e848 0x10000760c9c186e8 0x719fe3c3c78ff8eb 0x5b719fe3c3c78ff8

def z464 : W := mkw 0x16508004585b5b20 0x0016508004585b5b 0xde70e000387ffffc 0x0dde70e000387fff

def z465 : W := mkw 0xe9af61dde7b6f84b 0xd1e9af61dde7b6f8 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z466 : W := mkw 0x021a048300000000 0x04021a0483000000 0x001f0003c0000001 0x10001f0003c00000

def z467 : W := mkw 0xb6f4ed3ed85b5b20 0x3bb6f4ed3ed85b5b 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z468 : W := mkw 0xffffffbfff7fdb21 0xffffffffbfff7fdb 0xffffffffffffffff 0xffffffffffffffff

def z469 : W := mkw 0xdded400037648001 0xc1dded4000376480 0x5fef00003ff0000f 0x0e5fef00003ff000

def z470 : W := mkw 0xaffeffbf8230d042 0x3faffeffbf8230d0 0x6fffffffc071c04f 0xf06fffffffc071c0

def z471 : W := mkw 0x16508c2618591320 0x0816508c26185913 0xfe601c3c38703f3c 0xacfe601c3c38703f

def z472 : W := mkw 0xb4e4e93c90515220 0x3bb4e4e93c905152 0x0060e03c0071c040 0x200060e03c0071c0

def z473 : W := mkw 0xb4e4693c9270d246 0x52b4e4693c9270d2 0x0060e03c0071c040 0x200060e03c0071c0

def z474 : W := mkw 0x1440ac2ed0535b20 0x081440ac2ed0535b 0xa060fc3fc071ff70 0xb0a060fc3fc071ff

def z475 : W := mkw 0xb4e769fdd3f6fa4e 0x52b4e769fdd3f6fa 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z476 : W := mkw 0x94e4e82c9271d221 0x4994e4e82c9271d2 0x0060e03c0071c040 0x200060e03c0071c0

def z477 : W := mkw 0x400300c16d8e2d18 0x80400300c16d8e2d 0xf19f03c3ff8e3fbb 0x5ff19f03c3ff8e3f

def z478 : W := mkw 0xdd40000034400000 0x40dd400000344000 0x0e00000038000004 0x040e000000380000

def z479 : W := mkw 0xe9ae53d126a02406 0x77e9ae53d126a024 0x018f03c007800003 0x42018f03c0078000

def z480 : W := mkw 0xdffffeefffffff39 0xcddffffeefffffff 0xffffffffffffffff 0xffffffffffffffff

def z481 : W := mkw 0x9ffcc00018490000 0x019ffcc000184900 0x5fffe000387fc0cf 0x0d5fffe000387fc0

def z482 : W := mkw 0xfde0015436f03002 0x40fde0015436f030 0x7fe003fc3ff0382e 0x6e7fe003fc3ff038

def z483 : W := mkw 0xaffa1fb300000000 0x06affa1fb3000000 0x6fff1fffc000000f 0xf06fff1fffc00000

def z484 : W := mkw 0xfde47b7cb6f0f646 0x52fde47b7cb6f0f6 0xffe0fffc3ff1ff7e 0xeeffe0fffc3ff1ff

def z485 : W := mkw 0x70a761ddfffff84b 0xd070a761ddfffff8 0x71ffe3fffffff8eb 0x7f71ffe3fffffff8

def z486 : W := mkw 0x1440882010410220 0x0814408820104102 0x0000000000000000 0x0000000000000000

def z487 : W := mkw 0x70a0015436f03606 0x4070a0015436f036 0xf1e003fc3ff03f3a 0x6ef1e003fc3ff03f

def z488 : W := mkw 0x1000000012618001 0x4010000000126180 0x000000000071c040 0x00000000000071c0

def z489 : W := mkw 0x00002c2ec0125b20 0x0800002c2ec0125b 0xf070fc3fc07ffff8 0xb9f070fc3fc07fff

def z490 : W := mkw 0xdfffe089ff6fc849 0xd1dfffe089ff6fc8 0x5fffe003ffffc0cf 0x1f5fffe003ffffc0

def z491 : W := mkw 0x0000200c80105000 0x000000200c801050 0x0060e03c0071c040 0x200060e03c0071c0

def z492 : W := mkw 0xffffedfffffffb6b 0xd9ffffedfffffffb 0xffffffffffffffff 0xffffffffffffffff

def z493 : W := mkw 0x0000004040822d18 0x000000004040822d 0x8000000000003f30 0x008000000000003f

def z494 : W := mkw 0xafffe1ddc3b6f84a 0x11afffe1ddc3b6f8 0x7fffe3ffc7fff8ef 0x7b7fffe3ffc7fff8

def z495 : W := mkw 0xb4e0093412701206 0x42b4e00934127012 0xfe601c3c38703f3c 0xacfe601c3c38703f

def z496 : W := mkw 0x4b1bb6cbed8f6d38 0x8c4b1bb6cbed8f6d 0xff9fffc3ff8fffff 0xdfff9fffc3ff8fff

def z497 : W := mkw 0xdf50be2efc5b5f24 0x4adf50be2efc5b5f 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z498 : W := mkw 0xdd401a2434501604 0x42dd401a24345016 0xfe601c3c38703f3c 0xacfe601c3c38703f

def z499 : W := mkw 0xfffffffffddf7f38 0xbffffffffffddf7f 0xffffffffffffffff 0xffffffffffffffff

def z500 : W := mkw 0xd9ad40003f6d8001 0xc1d9ad40003f6d80 0x118f00003fffc0c3 0x0f118f00003fffc0

def z501 : W := mkw 0xaffeffbfc0125800 0x3faffeffbfc01258 0x7fffffffc07ff8ef 0xf97fffffffc07ff8

def z502 : W := mkw 0xb4e0a93c92715226 0x4ab4e0a93c927152 0x0060e03c0071c040 0x200060e03c0071c0

def z503 : W := mkw 0xdde5400037648000 0x40dde54000376480 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z504 : W := mkw 0x065eecab80000000 0x3d065eecab800000 0x6e7ffc3fc000000d 0xb06e7ffc3fc00000

def z505 : W := mkw 0x1440a82cd0535a20 0x081440a82cd0535a 0x7070e03fc07ff8e8 0x397070e03fc07ff8

def z506 : W := mkw 0xb4e4e93892618001 0x7bb4e4e938926180 0x0060e03c0071c040 0x200060e03c0071c0

def z507 : W := mkw 0x4b1b04836d0e0918 0x844b1b04836d0e09 0x5f9f0003ff8e008f 0x1f5f9f0003ff8e00

def z508 : W := mkw 0x80a4400002208001 0x4180a44000022080 0x0000000000000000 0x0000000000000000

def z509 : W := mkw 0xede01b7026a02406 0x42ede01b7026a024 0x6fe01ffc0780000e 0xe26fe01ffc078000

def z510 : W := mkw 0x000300c543b6f84a 0x00000300c543b6f8 0x719f03c3c7fff8eb 0x5b719f03c3c7fff8

def z511 : W := mkw 0xe9af539127248001 0xf7e9af5391272480 0x018f03c007800003 0x42018f03c0078000

def z512 : W := mkw 0x22bfe1ddcbbff84b 0x9122bfe1ddcbbff8 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z513 : W := mkw 0xfde0bb7cb6f17626 0x4afde0bb7cb6f176 0xffe0fffc3ff1ff7e 0xeeffe0fffc3ff1ff

def z514 : W := mkw 0x20a6619dc0125800 0x1020a6619dc01258 0x71ffe3ffc07ff8eb 0x7971ffe3ffc07ff8

def z515 : W := mkw 0x6bbf61ddefbef84a 0x906bbf61ddefbef8 0x7fffe3fffffff8ef 0x7f7fffe3fffffff8

def z516 : W := mkw 0x8908120000000000 0x2789081200000000 0x0000000000000000 0x0000000000000000

def z517 : W := mkw 0xbffeffbf90515220 0x3fbffeffbf905152 0x6fffffffc071c04f 0xf06fffffffc071c0

def z518 : W := mkw 0x1650a00cd85b5800 0x001650a00cd85b58 0x7e70e03ff87ff8ec 0x3d7e70e03ff87ff8

def z519 : W := mkw 0x20001b3000000000 0x0220001b30000000 0x20001ffc00000000 0xe020001ffc000000

def z520 : W := mkw 0xfde761ddf7f6f84a 0x50fde761ddf7f6f8 0x7fffe3fffffff8ef 0x7f7fffe3fffffff8

def z521 : W := mkw 0x0000004402b03002 0x000000004402b030 0x1000000007f03820 0x0a1000000007f038

def z522 : W := mkw 0xffffffffbffdb607 0xffffffffffbffdb6 0xffffffffffffffff 0xffffffffffffffff

def z523 : W := mkw 0xfdeb1bf537f4361e 0xc6fdeb1bf537f436 0xffef1ffc3ff03f3f 0xeeffef1ffc3ff03f

def z524 : W := mkw 0x000460088000c040 0x10000460088000c0 0x0000e0000001c040 0x000000e0000001c0

def z525 : W := mkw 0x400100002d0c0000 0x80400100002d0c00 0x100000003f8e0080 0x0f100000003f8e00

def z526 : W := mkw 0xa9ae7fbb80000000 0x3fa9ae7fbb800000 0x218f1fffc0000003 0xf0218f1fffc00000

def z527 : W := mkw 0xdfffc0c17fefa809 0xc1dfffc0c17fefa8 0x7fffe3c3fffff8ef 0x5f7fffe3c3fffff8

def z528 : W := mkw 0xafffffbbc106c848 0x3fafffffbbc106c8 0x6fffffffc00fc0cf 0xf16fffffffc00fc0

def z529 : W := mkw 0x021fc483490f8919 0x85021fc483490f89 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z530 : W := mkw 0x02102c2ec81a5b20 0x0802102c2ec81a5b 0xfe101c3ff80e3fbc 0xbdfe101c3ff80e3f

def z531 : W := mkw 0xdffdd2403feda401 0xc1dffdd2403feda4 0xffffffc03fffffff 0xcfffffffc03fffff

def z532 : W := mkw 0x8ffcde2200000000 0x2f8ffcde22000000 0x4ffffc000000000f 0x804ffffc00000000

def z533 : W := mkw 0x02100402480a0900 0x0002100402480a09 0x00100003c00e0080 0x1100100003c00e00

def z534 : W := mkw 0x20a661dd82b03002 0x1020a661dd82b030 0x71ffe3ffc7f0382b 0x7a71ffe3ffc7f038

def z535 : W := mkw 0xfff7ffffffffff6e 0x5afff7ffffffffff 0xffffffffffffffff 0xffffffffffffffff

def z536 : W := mkw 0x00000000480a0900 0x0000000000480a09 0x90000000380e3fb0 0x0d90000000380e3f

def z537 : W := mkw 0xdf5b1ee37dce2f1c 0xc6df5b1ee37dce2f 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z538 : W := mkw 0x20a661ddc092784a 0x1020a661ddc09278 0x61ffe3ffc000382b 0x7061ffe3ffc00038

def z539 : W := mkw 0x6bbf57d36faead5a 0x946bbf57d36faead 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z540 : W := mkw 0x0210800008090000 0x0002108000080900 0x0010e000000fc0c0 0x010010e000000fc0

def z541 : W := mkw 0xfff81f763ef83716 0xc6fff81f763ef837 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z542 : W := mkw 0xbffeffbf92701206 0x7fbffeffbf927012 0x6fffffffc070000f 0xf06fffffffc07000

def z543 : W := mkw 0x1000000018490000 0x0010000000184900 0x10000000387fc0c0 0x0d10000000387fc0

def z544 : W := mkw 0xcbbf56c36faead19 0xc5cbbf56c36faead 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z545 : W := mkw 0x1440a82cd85b5b20 0x081440a82cd85b5b 0x9060e03c387ffff0 0x2d9060e03c387fff

def z546 : W := mkw 0x021de40ac90fc921 0x89021de40ac90fc9 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z547 : W := mkw 0x4b1dc0002d0d8001 0x814b1dc0002d0d80 0x5f9fe0003f8fc0cf 0x0f5f9fe0003f8fc0

def z548 : W := mkw 0xcbbd40002f2c8001 0xc1cbbd40002f2c80 0x5f9f00003f8e008f 0x0f5f9f00003f8e00

def z549 : W := mkw 0x1653acefd9df7b28 0x081653acefd9df7b 0xffffffffffffffff 0xffffffffffffffff

def z550 : W := mkw 0x36f6edbfd85b5b20 0x1836f6edbfd85b5b 0xfffffffff87fffff 0xfdfffffffff87fff

def z551 : W := mkw 0x1650ac2ad84b4b20 0x081650ac2ad84b4b 0x8e10fc03f80fc7d4 0x958e10fc03f80fc7

def z552 : W := mkw 0x5b1900003f6d8001 0xc05b1900003f6d80 0x5f9f00003fffc0cf 0x0f5f9f00003fffc0

def z553 : W := mkw 0x22bfe5dfc3b6f84a 0x3d22bfe5dfc3b6f8 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z554 : W := mkw 0x1657ecafd95fdb68 0x181657ecafd95fdb 0xfe7ffc3ff87ffffd 0xbdfe7ffc3ff87fff

def z555 : W := mkw 0x0002048340020918 0x0400020483400209 0x00000003c0000000 0x1000000003c00000

def z556 : W := mkw 0x4b1fd6c36d8fad19 0x854b1fd6c36d8fad 0xff9fffc3ff8fffff 0xdfff9fffc3ff8fff

def z557 : W := mkw 0x1000000410501200 0x0010000004105012 0x9000000038703f30 0x0c9000000038703f

def z558 : W := mkw 0xfde01b747efb7f26 0x42fde01b747efb7f 0xffe01ffc3ffffffe 0xefffe01ffc3fffff

def z559 : W := mkw 0x0004e00880000000 0x390004e008800000 0x0000e00000000000 0x000000e000000000

def z560 : W := mkw 0x4b1a16c324802400 0x044b1a16c3248024 0xff9f1fc3ff803f3f 0xdeff9f1fc3ff803f

def z561 : W := mkw 0xdfffe48bbf6d8001 0xfddfffe48bbf6d80 0x5fffe003ffffc0cf 0x1f5fffe003ffffc0

def z562 : W := mkw 0xaffeffbfc0125b20 0x3faffeffbfc0125b 0xefffffffc0003f3f 0xf0efffffffc0003f

def z563 : W := mkw 0x9440082010400204 0x4294400820104002 0x0000000000000000 0x0000000000000000

def z564 : W := mkw 0xfffffffffffff84b 0xfffffffffffffff8 0x7ffffffffffff8ef 0xff7ffffffffffff8

def z565 : W := mkw 0x0650ac2ac80a0900 0x080650ac2ac80a09 0xfe70fc3ff80e3fbc 0xbdfe70fc3ff80e3f

def z566 : W := mkw 0x00000000480b4920 0x0000000000480b49 0x00000000000fc0c0 0x0100000000000fc0

def z567 : W := mkw 0xd4e5c0003f6d8001 0xc1d4e5c0003f6d80 0x1060e0003fffc0c0 0x0f1060e0003fffc0

def z568 : W := mkw 0xeffffffba5842418 0xbfeffffffba58424 0x6fffffffc780000f 0xf26fffffffc78000

def z569 : W := mkw 0xdff080003e690000 0x40dff080003e6900 0x5ff0e0003fffc0ce 0x0f5ff0e0003fffc0

def z570 : W := mkw 0x000000040230d042 0x00000000040230d0 0x000000000071c040 0x00000000000071c0

def z571 : W := mkw 0x0650ac2ec0125800 0x080650ac2ec01258 0x7e70fc3fc07ff8ec 0xb97e70fc3fc07ff8

def z572 : W := mkw 0xdffb16c37fee2d18 0xc4dffb16c37fee2d 0xffff1fc3fffe3fbf 0xdfffff1fc3fffe3f

def z573 : W := mkw 0xc900120024000404 0x42c9001200240004 0x0000000000000000 0x0000000000000000

def z574 : W := mkw 0x490b12c16d8e2d18 0x84490b12c16d8e2d 0x918f03c03f8e3fb3 0x4f918f03c03f8e3f

def z575 : W := mkw 0x2000293880000000 0x3a20002938800000 0x0000003c00000000 0x200000003c000000

def z576 : W := mkw 0x16500c26585a1b00 0x0016500c26585a1b 0xfe701c3ff87e3fbc 0xbdfe701c3ff87e3f

def z577 : W := mkw 0x5000000036600000 0x4050000000366000 0x100000003ff00000 0x0e100000003ff000

def z578 : W := mkw 0x4b1b00c16d8e2808 0x804b1b00c16d8e28 0x7f9f03c3ff8e38af 0x5f7f9f03c3ff8e38

def z579 : W := mkw 0xdff900003f6c0000 0xc0dff900003f6c00 0x5fff00003ffe008f 0x0f5fff00003ffe00

def z580 : W := mkw 0xdff0ac2efe7b5b20 0x48dff0ac2efe7b5b 0xfff0fc3ffffffffe 0xbffff0fc3fffffff

def z581 : W := mkw 0xdde0082436701200 0x40dde00824367012 0xffe01c3c3ff03f3e 0xaeffe01c3c3ff03f

def z582 : W := mkw 0xdf5dc0003d4d8001 0xc1df5dc0003d4d80 0x0e1fe000380fc0c5 0x050e1fe000380fc0

def z583 : W := mkw 0x0000240ac0024920 0x080000240ac00249 0x00000003c0000000 0x1000000003c00000

def z584 : W := mkw 0x02190000090c0000 0x8002190000090c00 0x001f0000000e0081 0x01001f0000000e00

def z585 : W := mkw 0x1650882418591200 0x0016508824185912 0xfe70fc3c387ffffc 0xadfe70fc3c387fff

def z586 : W := mkw 0xa9af53d103a4a04a 0x37a9af53d103a4a0 0x018f03c007800003 0x42018f03c0078000

def z587 : W := mkw 0x22bf65dfcbbef95a 0x9422bf65dfcbbef9 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z588 : W := mkw 0x000300c101842008 0x00000300c1018420 0x018f03c007800003 0x42018f03c0078000

def z589 : W := mkw 0x89ac400000000000 0x0189ac4000000000 0x018f000000000003 0x00018f0000000000

def z590 : W := mkw 0x1652beefd8db7f38 0x0c1652beefd8db7f 0xfe70fffff87ffffc 0xfdfe70fffff87fff

def z591 : W := mkw 0x0000a00880014020 0x080000a008800140 0x0000e0000001c040 0x000000e0000001c0

def z592 : W := mkw 0x0000000440125b20 0x000000000440125b 0x8000000000003f30 0x008000000000003f

def z593 : W := mkw 0xb4e7e1ddd3f7f84b 0x51b4e7e1ddd3f7f8 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z594 : W := mkw 0x20a741d503b4b04a 0x1020a741d503b4b0 0x71ef03fc07f0382b 0x6a71ef03fc07f038

def z595 : W := mkw 0x0003008141060808 0x0000030081410608 0x001f0003c00e0081 0x11001f0003c00e00

def z596 : W := mkw 0x500100407fefad19 0xc0500100407fefad 0x900000003ffffff0 0x0f900000003fffff

def z597 : W := mkw 0xfffdd3503feda407 0xc3fffdd3503feda4 0x5fffe3c03fffc0cf 0x4f5fffe3c03fffc0

def z598 : W := mkw 0xfde55b7437f4b606 0x42fde55b7437f4b6 0xfffffffc3fffffff 0xeffffffffc3fffff

def z599 : W := mkw 0x1000000410515220 0x0010000004105152 0x000000000071c040 0x00000000000071c0

def z600 : W := mkw 0x000316c341862d18 0x04000316c341862d 0xf19f1fc3c78e3fbb 0xdbf19f1fc3c78e3f

def z601 : W := mkw 0xfffde11cbf7dd043 0xd1fffde11cbf7dd0 0x5fffe03c3fffc0cf 0x2f5fffe03c3fffc0

def z602 : W := mkw 0x0000000400101000 0x0000000004001010 0x7060003c00703828 0x287060003c007038

def z603 : W := mkw 0x1000200cd85b5b20 0x001000200cd85b5b 0xf070e03ff87ffff8 0x3df070e03ff87fff

def z604 : W := mkw 0xdde0004436f03606 0x40dde0004436f036 0xdfe000003ff03f3e 0x0edfe000003ff03f

def z605 : W := mkw 0x14400824585b5b20 0x0014400824585b5b 0xfe601c3c387ffffc 0xadfe601c3c387fff

def z606 : W := mkw 0xfffffffff7f6fe4e 0x7ffffffffff7f6fe 0xffffffffffffffff 0xffffffffffffffff

def z607 : W := mkw 0x0210040200000000 0x0002100402000000 0x6e101c03c000000c 0x906e101c03c00000

def z608 : W := mkw 0xbffeffbb98490000 0x3fbffeffbb984900 0x7ffffffff87fc0cf 0xfd7ffffffff87fc0

def z609 : W := mkw 0x500000447efb7f26 0x40500000447efb7f 0x900000003ffffff0 0x0f900000003fffff

def z610 : W := mkw 0xaffeffff82b03002 0x3faffeffff82b030 0x7fffffffc7f0382f 0xfa7fffffffc7f038

def z611 : W := mkw 0x0002248b80000000 0x3c0002248b800000 0x00000003c0000000 0x1000000003c00000

def z612 : W := mkw 0x0000000000000000 0x0000000000000000 0xfe001c0038003f3c 0x8cfe001c0038003f

def z613 : W := mkw 0x0218840200000000 0x2d02188402000000 0x0000000000000000 0x0000000000000000

def z614 : W := mkw 0xfde01b3036600000 0x42fde01b30366000 0x7fe01ffc3ff0000e 0xee7fe01ffc3ff000

def z615 : W := mkw 0xb4e01b7412f03606 0x42b4e01b7412f036 0xa0601ffc00703f30 0xe0a0601ffc00703f

def z616 : W := mkw 0x14402c2ed0525b20 0x0814402c2ed0525b 0xfe601c3ff8703f3c 0xbcfe601c3ff8703f

def z617 : W := mkw 0xafffffbb890d8001 0xbfafffffbb890d80 0x6fffffffc00fc0cf 0xf16fffffffc00fc0

def z618 : W := mkw 0x021ee48bc80b4920 0x3d021ee48bc80b49 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z619 : W := mkw 0x4bbf56c36faead18 0x844bbf56c36faead 0xffffffc3ffffffff 0xdfffffffc3ffffff

def z620 : W := mkw 0x1650a40ad84b4920 0x081650a40ad84b49 0x5e70e003f87fc0cc 0x1d5e70e003f87fc0

def z621 : W := mkw 0x5440086436f03606 0x405440086436f036 0xfe601c3c3ff03f3c 0xaefe601c3c3ff03f

def z622 : W := mkw 0xfde11b747ffe3f1e 0xc2fde11b747ffe3f 0xffe01ffc3ffe3fbe 0xefffe01ffc3ffe3f

def z623 : W := mkw 0xa0a0011002200006 0x42a0a00110022000 0x0000000000000000 0x0000000000000000

def z624 : W := mkw 0x70001b7436f03606 0x4270001b7436f036 0xb0001ffc3ff03f30 0xeeb0001ffc3ff03f

def z625 : W := mkw 0x500100443ffdb607 0xc0500100443ffdb6 0x900000003ffffff0 0x0f900000003fffff

def z626 : W := mkw 0x0000004400903606 0x0000000044009036 0x8000000000003f30 0x008000000000003f

def z627 : W := mkw 0xefffffbbad0c0000 0xbfefffffbbad0c00 0x7fffffffff8e008f 0xff7fffffffff8e00

def z628 : W := mkw 0xaffffffb83a4a04a 0x3faffffffb83a4a0 0x6fffffffc780000f 0xf26fffffffc78000

def z629 : W := mkw 0x00000c2200000320 0x0800000c22000003 0x80001c0000000710 0x8080001c00000007

def z630 : W := mkw 0x34e7e9fdd3f7fa6a 0x1834e7e9fdd3f7fa 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z631 : W := mkw 0x0b1b16c341862808 0x040b1b16c3418628 0x7f9f1fc3c78e38af 0xdb7f9f1fc3c78e38

def z632 : W := mkw 0xade77bfdc3b6f84a 0x12ade77bfdc3b6f8 0x7fffffffc7fff8ef 0xfb7fffffffc7fff8

def z633 : W := mkw 0x200761ddc196f84a 0x10200761ddc196f8 0x201fe3ffc00ff8e1 0x71201fe3ffc00ff8

def z634 : W := mkw 0x000212c100802418 0x04000212c1008024 0x000003c000000000 0x40000003c0000000

def z635 : W := mkw 0xa4e7e9fdc3b6f84a 0x3ba4e7e9fdc3b6f8 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z636 : W := mkw 0xc9a0000026200000 0x40c9a00000262000 0x0180000007800002 0x0201800000078000

def z637 : W := mkw 0xdf5b96c37dcf2d19 0xc5df5b96c37dcf2d 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z638 : W := mkw 0xb4e4c93412719207 0x43b4e4c934127192 0x0060e03c0071c040 0x200060e03c0071c0

def z639 : W := mkw 0x34e769fdd3f6fa4a 0x1034e769fdd3f6fa 0xffffffffffffffff 0xffffffffffffffff

def z640 : W := mkw 0xdf5980003d4d0001 0xc1df5980003d4d00 0x5f9f00003f8e008f 0x0f5f9f00003f8e00

def z641 : W := mkw 0xb4e0097412f03206 0x42b4e0097412f032 0x71e003fc07f0382a 0x6a71e003fc07f038

def z642 : W := mkw 0x490112406d8e2d18 0x80490112406d8e2d 0xff801fc03f8e3fbe 0xcfff801fc03f8e3f

def z643 : W := mkw 0x5f5b9ee37dcf2f38 0x8c5f5b9ee37dcf2f 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z644 : W := mkw 0x20a0015002a02002 0x0020a0015002a020 0x018003c007800002 0x42018003c0078000

def z645 : W := mkw 0x021b04c3498e2918 0x84021b04c3498e29 0x719f03c3c78e38ab 0x5b719f03c3c78e38

def z646 : W := mkw 0x00001a2000000604 0x0200001a20000006 0x80001c0000000710 0x8080001c00000007

def z647 : W := mkw 0x5900124436f03606 0x405900124436f036 0xff801fc03ff03f3e 0xceff801fc03ff03f

def z648 : W := mkw 0xfffcdb7436f03606 0x43fffcdb7436f036 0xfffffffc3ff03f3f 0xeefffffffc3ff03f

def z649 : W := mkw 0xb6f0ad3eda7b5b26 0x4ab6f0ad3eda7b5b 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z650 : W := mkw 0xdf589e2234400604 0x6fdf589e22344006 0x8e001c0038000714 0x848e001c00380007

def z651 : W := mkw 0x16508c22584b0b20 0x0816508c22584b0b 0xfe101c03f80e3fbc 0x9dfe101c03f80e3f

def z652 : W := mkw 0x200321ddc196784a 0x10200321ddc19678 0x719f03ffc78e38ab 0x7b719f03ffc78e38

def z653 : W := mkw 0x1650800018490000 0x0016508000184900 0x0e00000038000004 0x040e000000380000

def z654 : W := mkw 0x20a4411002208042 0x1020a44110022080 0x0000000000000000 0x0000000000000000

def z655 : W := mkw 0x0b1b1683490e0918 0x840b1b1683490e09 0x6f9f1fc3c00e008f 0xd16f9f1fc3c00e00

def z656 : W := mkw 0x20a761dd83b4f04a 0x1020a761dd83b4f0 0x01efe3fc07f1c043 0x6201efe3fc07f1c0

def z657 : W := mkw 0xddedc00037658001 0xc1ddedc000376580 0x01efe00007f1c043 0x0201efe00007f1c0

def z658 : W := mkw 0xfde01b7436f03606 0x42fde01b7436f036 0x01e003fc07f00002 0x6201e003fc07f000

def z659 : W := mkw 0xfde75bf537f4b64e 0x52fde75bf537f4b6 0xffef1ffc3ff03f3f 0xeeffef1ffc3ff03f

def z660 : W := mkw 0xbde01b3410501200 0x02bde01b34105012 0xffe01ffc38703f3e 0xecffe01ffc38703f

def z661 : W := mkw 0xfde0135036e02406 0x42fde0135036e024 0x5fe003c03ff0000e 0x4e5fe003c03ff000

def z662 : W := mkw 0x165dc000194d8001 0x81165dc000194d80 0x5e7fe000387fc0cd 0x0d5e7fe000387fc0

def z663 : W := mkw 0xb4e4e11c9271d043 0x51b4e4e11c9271d0 0x0060e03c0071c040 0x200060e03c0071c0

def z664 : W := mkw 0x00a76089c326c848 0x1000a76089c326c8 0x51ffe003c7ffc0cb 0x1b51ffe003c7ffc0

def z665 : W := mkw 0x20a777dfc3b6fd5a 0x1420a777dfc3b6fd 0xf1ffffffc7fffffb 0xfbf1ffffffc7ffff

def z666 : W := mkw 0x5f50be6efcdb7f20 0x085f50be6efcdb7f 0xfff0fffffffffffe 0xfffff0ffffffffff

def z667 : W := mkw 0x6b1b1ff76d9e3f1e 0x866b1b1ff76d9e3f 0xff9f1fffff8e3fbf 0xffff9f1fffff8e3f

def z668 : W := mkw 0x0210000008080000 0x0002100000080800 0x5e100000380e008c 0x0d5e100000380e00

def z669 : W := mkw 0xdf588c223c490321 0xc9df588c223c4903 0x8e001c0038000714 0x848e001c00380007

def z670 : W := mkw 0x200221ddc092784a 0x10200221ddc09278 0x7070e3ffc07ff8e8 0x797070e3ffc07ff8

def z671 : W := mkw 0x00002008c0024800 0x0000002008c00248 0x0010e003c00fc0c0 0x110010e003c00fc0

def z672 : W := mkw 0x20a761ddc3b6f84a 0x1020a761ddc3b6f8 0x218f03ffc7803823 0x72218f03ffc78038

def z673 : W := mkw 0xfde01b3436701606 0x42fde01b34367016 0x8e601c3c38700714 0xa48e601c3c387007

def z674 : W := mkw 0xdffdc0003f6d8001 0xc1dffdc0003f6d80 0x0f8f00003f800007 0x060f8f00003f8000

def z675 : W := mkw 0xfffefffffefb7f26 0x7ffffefffffefb7f 0xffffffffffffffff 0xffffffffffffffff

def z676 : W := mkw 0x00002c2a80000000 0x0800002c2a800000 0x20001c3fc0000000 0xb020001c3fc00000

def z677 : W := mkw 0xaff0bf3a80000000 0x0aaff0bf3a800000 0x6ff0ffffc000000e 0xf06ff0ffffc00000

def z678 : W := mkw 0xfff91b743ffc3606 0xc2fff91b743ffc36 0xffff1ffc3ffe3fbf 0xefffff1ffc3ffe3f

def z679 : W := mkw 0xaffed39100000000 0x37affed391000000 0x4fffe3c00000000f 0x404fffe3c0000000

def z680 : W := mkw 0x000100004106c848 0x00000100004106c8 0x00000000000fc0c0 0x0100000000000fc0

def z681 : W := mkw 0x0000082400101200 0x0000000824001012 0xa0001c3c00003f30 0xa0a0001c3c00003f

def z682 : W := mkw 0x0b18160200000000 0x040b181602000000 0x0e001c0000000004 0x800e001c00000000

def z683 : W := mkw 0x20a5615cc3b6f84a 0x1020a5615cc3b6f8 0x1060e03c07fff8e0 0x2b1060e03c07fff8

def z684 : W := mkw 0x1650ac2ed85b5b20 0x081650ac2ed85b5b 0x0070e03fc07fc0c0 0x310070e03fc07fc0

def z685 : W := mkw 0xe9ab13d127a4241e 0xc6e9ab13d127a424 0x018f03c007800003 0x42018f03c0078000

def z686 : W := mkw 0x20a661ddc2b2f84a 0x1020a661ddc2b2f8 0x2060e3ffc071f860 0x702060e3ffc071f8

def z687 : W := mkw 0x0218040208080110 0x8402180402080801 0x0000000000000000 0x0000000000000000

def z688 : W := mkw 0x5b1b16c77ffe3f1e 0xc45b1b16c77ffe3f 0xff9f1fc3fffe3fbf 0xdfff9f1fc3fffe3f

def z689 : W := mkw 0x021b16c3498e2d18 0x84021b16c3498e2d 0xa01f1fc3c00e3fb1 0xd1a01f1fc3c00e3f

def z690 : W := mkw 0x06508c2200000000 0x0806508c22000000 0x0e001c0000000004 0x800e001c00000000

def z691 : W := mkw 0xfff09f763ef93726 0x4afff09f763ef937 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z692 : W := mkw 0x0210a40a80000000 0x080210a40a800000 0x0010e003c0000000 0x100010e003c00000

def z693 : W := mkw 0xcffdc00027248001 0xc1cffdc000272480 0x4fffe0000780000f 0x024fffe000078000

def z694 : W := mkw 0xfffdff7effffff27 0xcbfffdff7effffff 0xffffffffffffffff 0xffffffffffffffff

def z695 : W := mkw 0x165dec2ed95fdb21 0x89165dec2ed95fdb 0xfe7ffc3ff87ffffd 0xbdfe7ffc3ff87fff

def z696 : W := mkw 0x490216c364822d18 0x04490216c364822d 0xff801fc3ff803f3e 0xdeff801fc3ff803f

def z697 : W := mkw 0xe9a773dde7b6fc4e 0x52e9a773dde7b6fc 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z698 : W := mkw 0x4b1b16c325842418 0x844b1b16c3258424 0x6f9f1fc3c780000f 0xd26f9f1fc3c78000

def z699 : W := mkw 0x20a221ddc2b2784a 0x1020a221ddc2b278 0x71e003ffc7f0382a 0x7a71e003ffc7f038

def z700 : W := mkw 0x400000002c080510 0x80400000002c0805 0x8000000038000710 0x0480000000380007

def z701 : W := mkw 0x021fe089c90fc849 0x91021fe089c90fc8 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z702 : W := mkw 0xdf5896023c490511 0xc5df5896023c4905 0x8e001c0038000714 0x848e001c00380007

def z703 : W := mkw 0x1650ac2a98490000 0x081650ac2a984900 0x7e70fc3ff87fc0cc 0xbd7e70fc3ff87fc0

def z704 : W := mkw 0x5000000034400604 0x4050000000344006 0x8000000038000710 0x0480000000380007

def z705 : W := mkw 0xfde03b7cf6f27e06 0x42fde03b7cf6f27e 0xfff0fffffffffffe 0xfffff0ffffffffff

def z706 : W := mkw 0x1f5abeafd85b5b20 0x0c1f5abeafd85b5b 0xfffffffff87fffff 0xfdfffffffff87fff

def z707 : W := mkw 0x200225dfc092796a 0x18200225dfc09279 0x200003ffc0003820 0x70200003ffc00038

def z708 : W := mkw 0x94e6d6c352e3ad19 0x4594e6d6c352e3ad 0xa060ffc3c071ff70 0xd0a060ffc3c071ff

def z709 : W := mkw 0xb4e4e93c9271d262 0x3bb4e4e93c9271d2 0x0060e03c0071c040 0x200060e03c0071c0

def z710 : W := mkw 0xade6619980000000 0x10ade66199800000 0x6fffe3ffc000000f 0x706fffe3ffc00000

def z711 : W := mkw 0xfde01b7436f17626 0x42fde01b7436f176 0xffe01ffc3ff1ff7e 0xeeffe01ffc3ff1ff

def z712 : W := mkw 0xabbeffbb80000000 0x3fabbeffbb800000 0x219fffffc0000003 0xf0219fffffc00000

def z713 : W := mkw 0xadee7bb980000000 0x37adee7bb9800000 0x6fffffffc000000f 0xf06fffffffc00000

def z714 : W := mkw 0xdf5980003d4d0001 0xc1df5980003d4d00 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z715 : W := mkw 0x20a67bb980000000 0x1220a67bb9800000 0x61ffffffc000000b 0xf061ffffffc00000

def z716 : W := mkw 0x1650a40ed85b5900 0x001650a40ed85b59 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z717 : W := mkw 0xfde01b7436f0f646 0x42fde01b7436f0f6 0xffe01ffc3ff1ff7e 0xeeffe01ffc3ff1ff

def z718 : W := mkw 0xe4e5e978ed8e2d18 0xbbe4e5e978ed8e2d 0x9060e03c3f8e3fb0 0x2f9060e03c3f8e3f

def z719 : W := mkw 0x00a1004443b6f84a 0x0000a1004443b6f8 0x51e0000007fff8ea 0x0b51e0000007fff8

def z720 : W := mkw 0x221ddb74099db607 0x83221ddb74099db6 0xa01ffffc000ffff1 0xe1a01ffffc000fff

def z721 : W := mkw 0x200233ddc092784a 0x36200233ddc09278 0x200003ffc0003820 0x70200003ffc00038

def z722 : W := mkw 0xaffeffbb80000000 0x3faffeffbb800000 0x2f8f1fffc0000007 0xf02f8f1fffc00000

def z723 : W := mkw 0xdffdde223f6d8321 0xefdffdde223f6d83 0xdffffc003fffc7df 0x8fdffffc003fffc7

def z724 : W := mkw 0x4b1916466fbefd5a 0x844b1916466fbefd 0x9e001c003ffffff4 0x8f9e001c003fffff

def z725 : W := mkw 0xcbbd40002f2c8001 0xc1cbbd40002f2c80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z726 : W := mkw 0xa9ae7fbb80000000 0x3fa9ae7fbb800000 0x61ffffffc000000b 0xf061ffffffc00000

def z727 : W := mkw 0xa0a761ddc3b6f84b 0x51a0a761ddc3b6f8 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z728 : W := mkw 0x000300c141862808 0x00000300c1418628 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z729 : W := mkw 0x1650ac2e98591200 0x081650ac2e985912 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z730 : W := mkw 0x14e5400013648000 0x0014e54000136480 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z731 : W := mkw 0x20a761ddc3b6f84a 0x1020a761ddc3b6f8 0xffffffffffffffff 0xffffffffffffffff

def z732 : W := mkw 0xdffdc0003f6d8511 0xc1dffdc0003f6d85 0xdfffe0003fffc7df 0x0fdfffe0003fffc7

def z733 : W := mkw 0x8f599e6643b6f84a 0x2f8f599e6643b6f8 0x1e001c0007fff8e4 0x8b1e001c0007fff8

def z734 : W := mkw 0x40a540002f2c8000 0x8040a540002f2c80 0x51ffe0003fffc0cb 0x0f51ffe0003fffc0

def z735 : W := mkw 0x9ffdc0001b6d8000 0x019ffdc0001b6d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z736 : W := mkw 0xe9af53d127a4a41f 0xc7e9af53d127a4a4 0x018f03c007800003 0x42018f03c0078000

def z737 : W := mkw 0x500100447fffff27 0xc0500100447fffff 0x900000003ffffff0 0x0f900000003fffff

def z738 : W := mkw 0x69001b7024802400 0x0269001b70248024 0xff801ffc3f803f3e 0xeeff801ffc3f803f

def z739 : W := mkw 0x20a761ddc1967808 0x1020a761ddc19678 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z740 : W := mkw 0x79001b7436f03606 0x4279001b7436f036 0xff801ffc3ff03f3e 0xeeff801ffc3ff03f

def z741 : W := mkw 0xbffeffbb90400200 0x3fbffeffbb904002 0xeffffffff800071f 0xf4effffffff80007

def z742 : W := mkw 0xebb0b75aeeab6d26 0x4aebb0b75aeeab6d 0x0190e3c3c78fc0c2 0x530190e3c3c78fc0

def z743 : W := mkw 0x5d4bbaedb5d57638 0x8c5d4bbaedb5d576 0x01efe3fc07f1c043 0x6201efe3fc07f1c0

def z744 : W := mkw 0xfde81b7436f03606 0x67fde81b7436f036 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z745 : W := mkw 0xfffeffbbbc490605 0xfffffeffbbbc4906 0xeffffffff800071f 0xf4effffffff80007

def z746 : W := mkw 0x20a6619980000000 0x1020a66199800000 0x218f03ffc0000003 0x70218f03ffc00000

def z747 : W := mkw 0x221ee59b80000000 0x3d221ee59b800000 0x201fe3ffc0000001 0x70201fe3ffc00000

def z748 : W := mkw 0x200237dfc092784a 0x14200237dfc09278 0x20001fffc0003820 0xf020001fffc00038

def z749 : W := mkw 0x84e5c00003248000 0x0184e5c000032480 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z750 : W := mkw 0x20a6619980000000 0x1020a66199800000 0x71ffe3ffc07fc0cb 0x7971ffe3ffc07fc0

def z751 : W := mkw 0xdffdc4023f6d8111 0xc5dffdc4023f6d81 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z752 : W := mkw 0xd4e5c0003f6d8001 0xc1d4e5c0003f6d80 0x51ffe0003fffc0cb 0x0f51ffe0003fffc0

def z753 : W := mkw 0xfd401b7434d03606 0x42fd401b7434d036 0xff801ffc3f803f3e 0xeeff801ffc3f803f

def z754 : W := mkw 0x2b1effbb80000000 0x3f2b1effbb800000 0x6f9fffffc000000f 0xf06f9fffffc00000

def z755 : W := mkw 0x50a5400037648000 0x4050a54000376480 0x51ffe0003fffc0cb 0x0f51ffe0003fffc0

def z756 : W := mkw 0x0001004443b6f84a 0x000001004443b6f8 0x0000000007803820 0x0200000000078038

def z757 : W := mkw 0xdffdc0003f6d8605 0xc1dffdc0003f6d86 0xdfffe0003fffc7df 0x0fdfffe0003fffc7

def z758 : W := mkw 0x500540003f6d8001 0xc0500540003f6d80 0x101fe0003fffc0c1 0x0f101fe0003fffc0

def z759 : W := mkw 0x5001004477f6f84a 0x405001004477f6f8 0x100000003ffff8e0 0x0f100000003ffff8

def z760 : W := mkw 0xfde09b7436f13607 0x43fde09b7436f136 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z761 : W := mkw 0xdffdda203f6d8001 0xc3dffdda203f6d80 0x5ffffc003fffc0cf 0x8f5ffffc003fffc0

def z762 : W := mkw 0x2b1a379b80000000 0x142b1a379b800000 0x6f9f1fffc000000f 0xf06f9f1fffc00000

def z763 : W := mkw 0xff5aa1ddfcdb784b 0xd1ff5aa1ddfcdb78 0x2e0003fff8003824 0x742e0003fff80038

def z764 : W := mkw 0xbffeffbb98490320 0x3fbffeffbb984903 0xfffffffff87fc7df 0xfdfffffffff87fc7

def z765 : W := mkw 0xaffeffbb88090120 0x3faffeffbb880901 0x6fffffffc000000f 0xf06fffffffc00000

def z766 : W := mkw 0x2006619980000000 0x1020066199800000 0x201fe3ffc0000001 0x70201fe3ffc00000

def z767 : W := mkw 0xdffdc8203f6d8205 0xc3dffdc8203f6d82 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z768 : W := mkw 0xaffeedbb80000000 0x19affeedbb800000 0x6fffffffc000000f 0xf06fffffffc00000

def z769 : W := mkw 0xdd477aa9f546ce4c 0x52dd477aa9f546ce 0x8e1ffc03f80fc7d5 0x958e1ffc03f80fc7

def z770 : W := mkw 0x0001004443b6380a 0x000001004443b638 0x1000000007fe38a0 0x0b1000000007fe38

def z771 : W := mkw 0x200229fdc0927a4e 0x12200229fdc0927a 0x200003ffc0003820 0x70200003ffc00038

def z772 : W := mkw 0x20a761dd83b4b002 0x1020a761dd83b4b0 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z773 : W := mkw 0x0652acab80000000 0x080652acab800000 0x6fffffffc000000f 0xf06fffffffc00000

def z774 : W := mkw 0xdffdc0003f6d8321 0xc1dffdc0003f6d83 0xdfffe0003fffc7df 0x0fdfffe0003fffc7

def z775 : W := mkw 0x290a3fbb80000000 0x3e290a3fbb800000 0x218f1fffc0000003 0xf0218f1fffc00000

def z776 : W := mkw 0x20a669b980000000 0x3a20a669b9800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z777 : W := mkw 0x20a7619dc336d800 0x1020a7619dc336d8 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z778 : W := mkw 0x000100444bbff84b 0x80000100444bbff8 0x1000000007fff8e0 0x0b1000000007fff8

def z779 : W := mkw 0xaf5effbb80000000 0x3faf5effbb800000 0x2e1fffffc0000005 0xf02e1fffffc00000

def z780 : W := mkw 0x0001004443b6fe4e 0x000001004443b6fe 0x9000000007fffff0 0x0b9000000007ffff

def z781 : W := mkw 0xaffeffbb80000510 0x3faffeffbb800005 0xefffffffc000071f 0xf0efffffffc00007

def z782 : W := mkw 0x400100446d9e7d5a 0x80400100446d9e7d 0x900000003f8e3fb0 0x0f900000003f8e3f

def z783 : W := mkw 0xa0a761ddc3b6f84e 0x52a0a761ddc3b6f8 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z784 : W := mkw 0x10a540001b6d8000 0x0010a540001b6d80 0x51ffe0003fffc0cb 0x0f51ffe0003fffc0

def z785 : W := mkw 0xdf589e223c490725 0xcbdf589e223c4907 0x8e001c0038000714 0x848e001c00380007

def z786 : W := mkw 0x40a5400027248001 0xc040a54000272480 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z787 : W := mkw 0x490316c365862d18 0x04490316c365862d 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z788 : W := mkw 0xaff6ffbb80000000 0x1aaff6ffbb800000 0x6fffffffc000000f 0xf06fffffffc00000

def z789 : W := mkw 0x20a5411003248042 0x1020a54110032480 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z790 : W := mkw 0x500100447ffffe4f 0xc0500100447ffffe 0x900000003ffffff0 0x0f900000003fffff

def z791 : W := mkw 0x4b1b96c36d8f2d18 0x844b1b96c36d8f2d 0xff9fffc3ff8fffff 0xdfff9fffc3ff8fff

def z792 : W := mkw 0xb4e6e19992618001 0x51b4e6e199926180 0x61ffe3ffc071c04b 0x7061ffe3ffc071c0

def z793 : W := mkw 0x20a761d9c3a6a808 0x1020a761d9c3a6a8 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z794 : W := mkw 0x200233ddc0927c4a 0x10200233ddc0927c 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z795 : W := mkw 0xeffeffbba4000000 0x3feffeffbba40000 0x7fffffffff80000f 0xfe7fffffffff8000

def z796 : W := mkw 0xfde01b7436f03606 0x42fde01b7436f036 0xaf801ffc3f803f36 0xe6af801ffc3f803f

def z797 : W := mkw 0xadee7fbb80000000 0x3fadee7fbb800000 0x6fef1fffc000000f 0xf06fef1fffc00000

def z798 : W := mkw 0x2002219980000000 0x1020022199800000 0x619f03ffc000000b 0x70619f03ffc00000

def z799 : W := mkw 0xb9ae5395585b5b20 0x37b9ae5395585b5b 0x918f03c0387ffff3 0x4d918f03c0387fff

def z800 : W := mkw 0xfffdc9303f6d8001 0xc3fffdc9303f6d80 0x5fffe03c3fffc0cf 0x2f5fffe03c3fffc0

def z801 : W := mkw 0xa4e669b980000000 0x12a4e669b9800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z802 : W := mkw 0x1650ac2ed0525a00 0x081650ac2ed0525a 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z803 : W := mkw 0x34e01b7412f03606 0x0234e01b7412f036 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z804 : W := mkw 0xfffdd3103f6d8001 0xc3fffdd3103f6d80 0x5fffe3c03fffc0cf 0x4f5fffe3c03fffc0

def z805 : W := mkw 0x200225dfc092784a 0x3c200225dfc09278 0x200003ffc0003820 0x70200003ffc00038

def z806 : W := mkw 0xe9af53d127a4a45e 0xd6e9af53d127a4a4 0x018f03c007800003 0x42018f03c0078000

def z807 : W := mkw 0xdf589e223c490511 0xefdf589e223c4905 0x8e001c0038000714 0x848e001c00380007

def z808 : W := mkw 0x021b248bc90e4958 0x94021b248bc90e49 0x001f0003c00e0081 0x11001f0003c00e00

def z809 : W := mkw 0xb4e4e93c9271d266 0x5ab4e4e93c9271d2 0x0060e03c0071c040 0x200060e03c0071c0

def z810 : W := mkw 0xfde45b7436f0b607 0x43fde45b7436f0b6 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z811 : W := mkw 0x20a661ddc2b27802 0x1020a661ddc2b278 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z812 : W := mkw 0xaffeffbb80000000 0x3faffeffbb800000 0x7fffffffc07fc0cf 0xf97fffffffc07fc0

def z813 : W := mkw 0xdffdc4023f6d8101 0xc1dffdc4023f6d81 0xdffffc003fffc7df 0x8fdffffc003fffc7

def z814 : W := mkw 0x400100446fbe3d1a 0x80400100446fbe3d 0x900000003ffe3fb0 0x0f900000003ffe3f

def z815 : W := mkw 0x20a5411003248000 0x0020a54110032480 0x71ffe3fc07ffc0cb 0x6b71ffe3fc07ffc0

def z816 : W := mkw 0x06f5c00003248000 0x0006f5c000032480 0x5fffe00007ffc0cf 0x0b5fffe00007ffc0

def z817 : W := mkw 0xdf589e223c490724 0x6fdf589e223c4907 0x8e001c0038000714 0x848e001c00380007

def z818 : W := mkw 0xfffddf323f6d8001 0xeffffddf323f6d80 0x7ffffffc3fffc0cf 0xef7ffffffc3fffc0

def z819 : W := mkw 0x000100444bbef95a 0x80000100444bbef9 0x1000000007fff8e0 0x0b1000000007fff8

def z820 : W := mkw 0xddedc0003f6d8001 0xc1ddedc0003f6d80 0x11efe0003fffc0c3 0x0f11efe0003fffc0

def z821 : W := mkw 0x36f6e19998490000 0x1036f6e199984900 0x7fffe3fff87fc0cf 0x7d7fffe3fff87fc0

def z822 : W := mkw 0x4b1a16c32c882510 0x844b1a16c32c8825 0xff9f1fc3ff803f3f 0xdeff9f1fc3ff803f

def z823 : W := mkw 0x200221ddc0927b6a 0x10200221ddc0927b 0xa00003ffc0003f30 0x70a00003ffc0003f

def z824 : W := mkw 0x4bbd56022f2c8510 0x844bbd56022f2c85 0xdffffc003fffc7df 0x8fdffffc003fffc7

def z825 : W := mkw 0xaffeffbb82208042 0x3faffeffbb822080 0x6fffffffc000000f 0xf06fffffffc00000

def z826 : W := mkw 0x52bdc0003f6d8001 0xc152bdc0003f6d80 0x51ffe0003fffc0cb 0x0f51ffe0003fffc0

def z827 : W := mkw 0x0000200cc0125800 0x000000200cc01258 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z828 : W := mkw 0x4bbdc0002f2d8001 0x814bbdc0002f2d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z829 : W := mkw 0xeffeffbba6200000 0x7feffeffbba62000 0x6fffffffc780000f 0xf26fffffffc78000

def z830 : W := mkw 0x22beffbb80000000 0x3f22beffbb800000 0x61ffffffc000000b 0xf061ffffffc00000

def z831 : W := mkw 0xdffdc4023f6d8121 0xc9dffdc4023f6d81 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z832 : W := mkw 0x8ffefeab80000000 0x0d8ffefeab800000 0x6fffffffc000000f 0xf06fffffffc00000

def z833 : W := mkw 0xade67fbb80000000 0x3eade67fbb800000 0x6fffffffc000000f 0xf06fffffffc00000

def z834 : W := mkw 0x20a6619982208042 0x1020a66199822080 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z835 : W := mkw 0x421304c36d8e2d18 0x80421304c36d8e2d 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z836 : W := mkw 0xaffeffbb80000000 0x3faffeffbb800000 0x01ffe3ffc0000003 0x7001ffe3ffc00000

def z837 : W := mkw 0x20a6619982208000 0x1020a66199822080 0x61ffe3ffc071c04b 0x7061ffe3ffc071c0

def z838 : W := mkw 0x4b1b16836d0e0900 0x844b1b16836d0e09 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z839 : W := mkw 0xbde01b7412f03202 0x02bde01b7412f032 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z840 : W := mkw 0xaffcff3a80000000 0x0baffcff3a800000 0x6fffffffc000000f 0xf06fffffffc00000

def z841 : W := mkw 0x2bba179300000000 0x042bba1793000000 0x6fff1fffc000000f 0xf06fff1fffc00000

def z842 : W := mkw 0xfffeffbbbe690001 0xfffffeffbbbe6900 0x7ffffffffff0000f 0xfe7ffffffffff000

def z843 : W := mkw 0x0005400003248000 0x0000054000032480 0x101fe00007ffc0c1 0x0b101fe00007ffc0

def z844 : W := mkw 0x22bee19980000000 0x1122bee199800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z845 : W := mkw 0xdffd40003f6c8000 0xc0dffd40003f6c80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z846 : W := mkw 0x02bdc00003248000 0x0102bdc000032480 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z847 : W := mkw 0xfde09b7436f13626 0x4afde09b7436f136 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z848 : W := mkw 0x200321ddc196784a 0x10200321ddc19678 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z849 : W := mkw 0x20023fffc0927f6e 0x1a20023fffc0927f 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z850 : W := mkw 0xfde09b7436f13606 0x42fde09b7436f136 0xffe0fffc3ff1ff7e 0xeeffe0fffc3ff1ff

def z851 : W := mkw 0x4b1b16c36d8e2d18 0x844b1b16c36d8e2d 0xffffffc3ffffffff 0xdfffffffc3ffffff

def z852 : W := mkw 0x4001004467b6fc5a 0x804001004467b6fc 0x1000000007fff8e0 0x0b1000000007fff8

def z853 : W := mkw 0x02b5c0000b2d8000 0x0002b5c0000b2d80 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z854 : W := mkw 0x021fe48bc90ec958 0xbd021fe48bc90ec9 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z855 : W := mkw 0x021fe48bc90fc959 0x95021fe48bc90fc9 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z856 : W := mkw 0x70033fbbbf6d8001 0xfe70033fbbbf6d80 0x30001fffffffc0c0 0xff30001fffffffc0

def z857 : W := mkw 0xddedc00037658001 0xc1ddedc000376580 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z858 : W := mkw 0xdbbdc0003f6d8001 0xc1dbbdc0003f6d80 0x119fe0003fffc0c3 0x0f119fe0003fffc0

def z859 : W := mkw 0x89ad400003248000 0x0189ad4000032480 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z860 : W := mkw 0x20a66dbb80000000 0x1820a66dbb800000 0x61ffffffc000000b 0xf061ffffffc00000

def z861 : W := mkw 0x22b6659b80000000 0x1022b6659b800000 0x6fffffffc000000f 0xf06fffffffc00000

def z862 : W := mkw 0x7de01b7436f03602 0x007de01b7436f036 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z863 : W := mkw 0x6bbc771eae38d552 0x946bbc771eae38d5 0x8e60fc3c3871c754 0xa48e60fc3c3871c7

def z864 : W := mkw 0xdf5dc0003f6d8001 0xc1df5dc0003f6d80 0x1e1fe0003fffc0c5 0x0f1e1fe0003fffc0

def z865 : W := mkw 0x20a761ddc3b6fd5a 0x1020a761ddc3b6fd 0xf1ffe3ffc7fffffb 0x7bf1ffe3ffc7ffff

def z866 : W := mkw 0xaffeffbb80018001 0x3faffeffbb800180 0x6fffffffc001c04f 0xf06fffffffc001c0

def z867 : W := mkw 0xdffdc8203f6d8201 0xc1dffdc8203f6d82 0xdffffc003fffc7df 0x8fdffffc003fffc7

def z868 : W := mkw 0xfffeffbbb6600604 0x7ffffeffbbb66006 0xfffffffffff0071f 0xfefffffffffff007

def z869 : W := mkw 0x490312c16d8e2d18 0x80490312c16d8e2d 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z870 : W := mkw 0xaffeffbb80000604 0x3faffeffbb800006 0xefffffffc000071f 0xf0efffffffc00007

def z871 : W := mkw 0xfffeffbbb6618001 0x7ffffeffbbb66180 0x7ffffffffff1c04f 0xfe7ffffffffff1c0

def z872 : W := mkw 0xaffef39980000000 0x37affef399800000 0x6fffe3ffc000000f 0x706fffe3ffc00000

def z873 : W := mkw 0xfffeffbbbc490321 0xfffffeffbbbc4903 0xeffffffff800071f 0xf4effffffff80007

def z874 : W := mkw 0xfde01b7034c02604 0x42fde01b7034c026 0xffe01ffc3f803f3e 0xeeffe01ffc3f803f

def z875 : W := mkw 0xeffeffbba4000400 0x3feffeffbba40004 0xeffffffff800071f 0xf4effffffff80007

def z876 : W := mkw 0x500100447ffffb6b 0xc0500100447ffffb 0x900000003ffffff0 0x0f900000003fffff

def z877 : W := mkw 0x20023fffc0927d5a 0x3e20023fffc0927d 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z878 : W := mkw 0x4900124424903400 0x0049001244249034 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z879 : W := mkw 0x1440a82cd0535a20 0x081440a82cd0535a 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z880 : W := mkw 0x49ad400027248000 0x8049ad4000272480 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z881 : W := mkw 0xbffeffbb9a698001 0x7fbffeffbb9a6980 0x7ffffffff87fc0cf 0xfd7ffffffff87fc0

def z882 : W := mkw 0xdd401a6434d03604 0x42dd401a6434d036 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z883 : W := mkw 0x36f7cdf31beda36a 0x1836f7cdf31beda3 0x8f8f1fc03f800717 0xc68f8f1fc03f8007

def z884 : W := mkw 0x490b12c165862c18 0x84490b12c165862c 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z885 : W := mkw 0xfde45b7436f03606 0x73fde45b7436f036 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z886 : W := mkw 0x4b1b16c325842418 0x844b1b16c3258424 0xff9f1fc3ff803f3f 0xdeff9f1fc3ff803f

def z887 : W := mkw 0x565dc0003f6d8001 0xc1565dc0003f6d80 0x5e7fe0003fffc0cd 0x0f5e7fe0003fffc0

def z888 : W := mkw 0xfffee199bc490001 0xd1fffee199bc4900 0x6fffe3fff800000f 0x746fffe3fff80000

def z889 : W := mkw 0xdffdc4023f6d8001 0xeddffdc4023f6d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z890 : W := mkw 0xcb1b16c36d8e2d19 0xc5cb1b16c36d8e2d 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z891 : W := mkw 0x29a6739980000000 0x1029a67399800000 0x6fffffffc000000f 0xf06fffffffc00000

def z892 : W := mkw 0x5f5abeabbc490730 0x8c5f5abeabbc4907 0xeffffffff800071f 0xf4effffffff80007

def z893 : W := mkw 0xfd401b7436f03606 0x42fd401b7436f036 0xbe001ffc3ff03f34 0xeebe001ffc3ff03f

def z894 : W := mkw 0x4b1b16c36d8eed58 0x844b1b16c36d8eed 0xff9f1fc3ff8fffff 0xdfff9f1fc3ff8fff

def z895 : W := mkw 0x5f599e667ddf7f38 0x8c5f599e667ddf7f 0x9e001c003ffffff4 0x8f9e001c003fffff

def z896 : W := mkw 0xfffeffbbbc490001 0xfffffeffbbbc4900 0x7ffffffff87fc0cf 0xfd7ffffffff87fc0

def z897 : W := mkw 0xbffeffbb90410001 0x7fbffeffbb904100 0x6fffffffc000000f 0xf06fffffffc00000

def z898 : W := mkw 0x4b1900002d0c0000 0x804b1900002d0c00 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z899 : W := mkw 0xdffdc8203f6d8221 0xc9dffdc8203f6d82 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z900 : W := mkw 0xfffeffbbbc490730 0xbffffeffbbbc4907 0xeffffffff800071f 0xf4effffffff80007

def z901 : W := mkw 0xdf589e223c490605 0xefdf589e223c4906 0x8e001c0038000714 0x848e001c00380007

def z902 : W := mkw 0x521ee4cfb6f03606 0x7d521ee4cfb6f036 0x901fe003fff03f31 0x1e901fe003fff03f

def z903 : W := mkw 0x021dc0000b2d8001 0x81021dc0000b2d80 0x101fe00007ffc0c1 0x0b101fe00007ffc0

def z904 : W := mkw 0x00a5404443b6f84a 0x0000a5404443b6f8 0x1060e00007fff8e0 0x0b1060e00007fff8

def z905 : W := mkw 0xfde45b7436f0b606 0x42fde45b7436f0b6 0xffe0fffc3ff1ff7e 0xeeffe0fffc3ff1ff

def z906 : W := mkw 0x6b1a37dfec9a7d5a 0x946b1a37dfec9a7d 0xae001ffff8003f34 0xf4ae001ffff8003f

def z907 : W := mkw 0x0b1a368b80000000 0x040b1a368b800000 0x6fffffffc000000f 0xf06fffffffc00000

def z908 : W := mkw 0x000320cdc3b6f84a 0x00000320cdc3b6f8 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z909 : W := mkw 0x500100447dde3f18 0x80500100447dde3f 0x900000003ffe3fb0 0x0f900000003ffe3f

def z910 : W := mkw 0xfffeffbbbe690000 0x7ffffeffbbbe6900 0x7fffffffffffc0cf 0xff7fffffffffffc0

def z911 : W := mkw 0x0002208980000000 0x0000022089800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z912 : W := mkw 0x02102c2ec81a5b20 0x0802102c2ec81a5b 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z913 : W := mkw 0xaffeffbb88090001 0xbfaffeffbb880900 0x6fffffffc000000f 0xf06fffffffc00000

def z914 : W := mkw 0xaffeffbb80000000 0x3faffeffbb800000 0xfffffffff8003f3f 0xfcfffffffff8003f

def z915 : W := mkw 0x1001004453f7fa6a 0x001001004453f7fa 0x1000000007fff8e0 0x0b1000000007fff8

def z916 : W := mkw 0xfffddb303f6d8605 0xc3fffddb303f6d86 0xfffffffc3fffc7df 0xeffffffffc3fffc7

def z917 : W := mkw 0xdde5c00037658001 0x41dde5c000376580 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z918 : W := mkw 0x021316c3498e2d18 0x04021316c3498e2d 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z919 : W := mkw 0x26f6ffbb80000000 0x3e26f6ffbb800000 0x6fffffffc000000f 0xf06fffffffc00000

def z920 : W := mkw 0x16fdc0001b6d8001 0x8116fdc0001b6d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z921 : W := mkw 0xdff980003f6d0000 0xc0dff980003f6d00 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z922 : W := mkw 0x500100447fffff7a 0x80500100447fffff 0x900000003ffffff0 0x0f900000003fffff

def z923 : W := mkw 0x14e5c00013658000 0x0014e5c000136580 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z924 : W := mkw 0x1001004459df7b28 0x001001004459df7b 0x900000003ffffff0 0x0f900000003fffff

def z925 : W := mkw 0x4b1b16c36d8e2d18 0x844b1b16c36d8e2d 0xaf8f1fc3ff803f37 0xd6af8f1fc3ff803f

def z926 : W := mkw 0x20a0015402b03002 0x0020a0015402b030 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z927 : W := mkw 0x22be659b80000000 0x1422be659b800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z928 : W := mkw 0xfde01b3436701200 0x42fde01b34367012 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z929 : W := mkw 0xfffdc1103f6d8001 0xc1fffdc1103f6d80 0x7fffe3fc3fffc0cf 0x6f7fffe3fc3fffc0

def z930 : W := mkw 0x56f5c0003f6d8001 0xc056f5c0003f6d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z931 : W := mkw 0x400100446d9e7f38 0x80400100446d9e7f 0x900000003f8e3fb0 0x0f900000003f8e3f

def z932 : W := mkw 0xcb1b16c36d8e2d18 0xa7cb1b16c36d8e2d 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z933 : W := mkw 0xede01b7426b03402 0x02ede01b7426b034 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z934 : W := mkw 0xdffcc0003e690000 0x41dffcc0003e6900 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z935 : W := mkw 0x5f599e223d4d0730 0x8c5f599e223d4d07 0xdffffc003fffc7df 0x8fdffffc003fffc7

def z936 : W := mkw 0xede01b7026a02406 0x42ede01b7026a024 0xffe01ffc3f803f3e 0xeeffe01ffc3f803f

def z937 : W := mkw 0xaffeffbb88080100 0x3faffeffbb880801 0xeffffffff800071f 0xf4effffffff80007

def z938 : W := mkw 0xdffdcc223f6d8001 0xc9dffdcc223f6d80 0x5ffffc003fffc0cf 0x8f5ffffc003fffc0

def z939 : W := mkw 0x26f6e19980000000 0x1026f6e199800000 0x6fffe3ffc000000f 0x706fffe3ffc00000

def z940 : W := mkw 0x49001a6424903600 0x0049001a64249036 0xff801ffc3f803f3e 0xeeff801ffc3f803f

def z941 : W := mkw 0x021fe48bc90f8919 0xbd021fe48bc90f89 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z942 : W := mkw 0x20023fffc0927e4e 0x3e20023fffc0927e 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z943 : W := mkw 0xaffee9b980000000 0x3baffee9b9800000 0x6fffe3ffc000000f 0x706fffe3ffc00000

def z944 : W := mkw 0x4b1b16c36d8fad19 0x844b1b16c36d8fad 0xff9f1fc3ff8fffff 0xdfff9f1fc3ff8fff

def z945 : W := mkw 0xaffeffbb80014020 0x3faffeffbb800140 0x6fffffffc001c04f 0xf06fffffffc001c0

def z946 : W := mkw 0x021b04c3498e2918 0x84021b04c3498e29 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z947 : W := mkw 0xfdec5b7436f03606 0x43fdec5b7436f036 0xffef1ffc3ff03f3f 0xeeffef1ffc3ff03f

def z948 : W := mkw 0xb4e4693c92701206 0x52b4e4693c927012 0x0060e03c00700000 0x200060e03c007000

def z949 : W := mkw 0x9650ac2ed85b5b20 0x2b9650ac2ed85b5b 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z950 : W := mkw 0xfde45b7436f03606 0x42fde45b7436f036 0xfffffffc3ff03f3f 0xeefffffffc3ff03f

def z951 : W := mkw 0x29ae739980000000 0x1429ae7399800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z952 : W := mkw 0xfffdc1103f6d8001 0xf3fffdc1103f6d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z953 : W := mkw 0xbffeffbb90410000 0x3fbffeffbb904100 0x6fffffffc071c04f 0xf06fffffffc071c0

def z954 : W := mkw 0xdffdc8203f6d8001 0xebdffdc8203f6d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z955 : W := mkw 0xa0a6619980000000 0x33a0a66199800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z956 : W := mkw 0xabbef79b80000000 0x3fabbef79b800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z957 : W := mkw 0x000100444196784a 0x0000010044419678 0x10000000078e38a0 0x0b10000000078e38

def z958 : W := mkw 0x94e5400013648000 0x4094e54000136480 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z959 : W := mkw 0x96fdc0001b6d8001 0xc196fdc0001b6d80 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z960 : W := mkw 0xaffeffbb80000320 0x3faffeffbb800003 0xefffffffc000071f 0xf0efffffffc00007

def z961 : W := mkw 0x4d401a6024802400 0x004d401a60248024 0xffe01ffc3f803f3e 0xeeffe01ffc3f803f

def z962 : W := mkw 0x0001004443b6f84a 0x000001004443b6f8 0x5070e00007fff8e8 0x0b5070e00007fff8

def z963 : W := mkw 0x8de5400003248000 0x008de54000032480 0x5fffe00007ffc0cf 0x0b5fffe00007ffc0

def z964 : W := mkw 0x5d401a6436f03606 0x405d401a6436f036 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z965 : W := mkw 0x7d401b7434d03606 0x027d401b7434d036 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z966 : W := mkw 0x24e669b980000000 0x1024e669b9800000 0x6fffffffc000000f 0xf06fffffffc00000

def z967 : W := mkw 0xe9af53d127a4a44e 0x77e9af53d127a4a4 0x018f03c007800003 0x42018f03c0078000

def z968 : W := mkw 0x20023bfdc092784a 0x1220023bfdc09278 0x20001fffc0003820 0xf020001fffc00038

def z969 : W := mkw 0x400100446fbef84a 0x80400100446fbef8 0x100000003ffff8e0 0x0f100000003ffff8

def z970 : W := mkw 0x20a221ddc092784a 0x1020a221ddc09278 0x61e003ffc000382a 0x7061e003ffc00038

def z971 : W := mkw 0x200233ddc0927c4e 0x12200233ddc0927c 0x200003ffc0003820 0x70200003ffc00038

def z972 : W := mkw 0xc9ad6c2ee736db21 0xc9c9ad6c2ee736db 0xa18f1c3fc7803f33 0xb2a18f1c3fc7803f

def z973 : W := mkw 0xcffdc00027248001 0xc1cffdc000272480 0x5fffe00007ffc0cf 0x0b5fffe00007ffc0

def z974 : W := mkw 0xb6fb0db75b7e1b1e 0xc6b6fb0db75b7e1b 0x007f003fc07e0081 0x31007f003fc07e00

def z975 : W := mkw 0x0001004441967808 0x0000010044419678 0x1000000007fff8e0 0x0b1000000007fff8

def z976 : W := mkw 0xe9af53d127a4a45b 0xd5e9af53d127a4a4 0x018f03c007800003 0x42018f03c0078000

def z977 : W := mkw 0xaf5abfbb80000000 0x3faf5abfbb800000 0x6f9f1fffc000000f 0xf06f9f1fffc00000

def z978 : W := mkw 0x8ffdde2203248000 0x2f8ffdde22032480 0x5ffffc0007ffc0cf 0x8b5ffffc0007ffc0

def z979 : W := mkw 0xaffee59b80000000 0x3daffee59b800000 0x6fffe3ffc000000f 0x706fffe3ffc00000

def z980 : W := mkw 0x200225dfc092795a 0x14200225dfc09279 0x200003ffc0003820 0x70200003ffc00038

def z981 : W := mkw 0xb4e4e93c9271d221 0x7bb4e4e93c9271d2 0x0060e03c0071c040 0x200060e03c0071c0

def z982 : W := mkw 0x0b1a3eab80000000 0x0c0b1a3eab800000 0x6f9f1fffc000000f 0xf06f9f1fffc00000

def z983 : W := mkw 0x0f5a1ea300000000 0x040f5a1ea3000000 0x6fff1fffc000000f 0xf06fff1fffc00000

def z984 : W := mkw 0x20a661ddc2b2f84a 0x1020a661ddc2b2f8 0x200003ffc0003820 0x70200003ffc00038

def z985 : W := mkw 0xade55b3003248000 0x02ade55b30032480 0x7ffffffc07ffc0cf 0xeb7ffffffc07ffc0

def z986 : W := mkw 0x4b1b16c32d8c2400 0x844b1b16c32d8c24 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z987 : W := mkw 0xeffeffbba4000404 0x7feffeffbba40004 0x6fffffffc000000f 0xf06fffffffc00000

def z988 : W := mkw 0x265effbb80000000 0x3f265effbb800000 0x6e7fffffc000000d 0xf06e7fffffc00000

def z989 : W := mkw 0x14402c2ed0525b20 0x0814402c2ed0525b 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z990 : W := mkw 0x00a5c00003258001 0x0100a5c000032580 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z991 : W := mkw 0x500100447ffeff5e 0xc0500100447ffeff 0x900000003ffffff0 0x0f900000003fffff

def z992 : W := mkw 0xa6feedbb80000000 0x3fa6feedbb800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z993 : W := mkw 0xaffeffbb88090000 0x3faffeffbb880900 0x6fffffffc00fc0cf 0xf16fffffffc00fc0

def z994 : W := mkw 0x9650ac2ed85b5b24 0x4a9650ac2ed85b5b 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z995 : W := mkw 0x4001004467b6fc4a 0x004001004467b6fc 0x900000003ffffff0 0x0f900000003fffff

def z996 : W := mkw 0x4b1316c36d8e2d08 0x004b1316c36d8e2d 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z997 : W := mkw 0x1001004453f6fa4a 0x001001004453f6fa 0x900000003ffffff0 0x0f900000003fffff

def z998 : W := mkw 0xade23bfdc092784a 0x12ade23bfdc09278 0x6fe01fffc000382e 0xf06fe01fffc00038

def z999 : W := mkw 0xadeeffbb80000000 0x3fadeeffbb800000 0x21efffffc0000003 0xf021efffffc00000

def z1000 : W := mkw 0xfde01b7436f1b607 0x42fde01b7436f1b6 0xffe01ffc3ff1ff7e 0xeeffe01ffc3ff1ff

def z1001 : W := mkw 0x02bd40000b2c8000 0x8002bd40000b2c80 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z1002 : W := mkw 0x20a76199c326c848 0x1020a76199c326c8 0x71ffe3ffc7ffc0cb 0x7b71ffe3ffc7ffc0

def z1003 : W := mkw 0xaffe7fbb80000000 0x16affe7fbb800000 0x6fffffffc000000f 0xf06fffffffc00000

def z1004 : W := mkw 0x021f648bc90e0918 0x94021f648bc90e09 0x001fe003c00e0081 0x11001fe003c00e00

def z1005 : W := mkw 0xdf589e223c490321 0xefdf589e223c4903 0x8e001c0038000714 0x848e001c00380007

def z1006 : W := mkw 0x021fe48bc90fc969 0x99021fe48bc90fc9 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z1007 : W := mkw 0xfffa1fb33c480714 0xc6fffa1fb33c4807 0xefff1ffff800071f 0xf4efff1ffff80007

def z1008 : W := mkw 0x4b1b16c365862c08 0x044b1b16c365862c 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z1009 : W := mkw 0xfde81b7436f03607 0xc3fde81b7436f036 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z1010 : W := mkw 0xdf589e223c490731 0xcddf589e223c4907 0x8e001c0038000714 0x848e001c00380007

def z1011 : W := mkw 0xe9af53d127a4a44f 0xd3e9af53d127a4a4 0x018f03c007800003 0x42018f03c0078000

def z1012 : W := mkw 0x100100445bfff84a 0x00100100445bfff8 0x100000003ffff8e0 0x0f100000003ffff8

def z1013 : W := mkw 0x5f5980003f6d8001 0xc05f5980003f6d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1014 : W := mkw 0x20a761ddc3b6fe4e 0x1020a761ddc3b6fe 0xf1ffe3ffc7fffffb 0x7bf1ffe3ffc7ffff

def z1015 : W := mkw 0x4001004467b6f84b 0xc04001004467b6f8 0x1000000007fff8e0 0x0b1000000007fff8

def z1016 : W := mkw 0x5b1dc0003f6d8001 0xc15b1dc0003f6d80 0x5f9fe0003fffc0cf 0x0f5f9fe0003fffc0

def z1017 : W := mkw 0x000220cdc0927808 0x00000220cdc09278 0x200003ffc0003820 0x70200003ffc00038

def z1018 : W := mkw 0xaffa3fbb80000000 0x3eaffa3fbb800000 0x6fff1fffc000000f 0xf06fff1fffc00000

def z1019 : W := mkw 0x9650ac2ed85b5b21 0x499650ac2ed85b5b 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z1020 : W := mkw 0x200221ddc0927d5a 0x10200221ddc0927d 0xa00003ffc0003f30 0x70a00003ffc0003f

def z1021 : W := mkw 0xdffdd2003f6d8001 0xc1dffdd2003f6d80 0x7fffffc03fffc0cf 0xcf7fffffc03fffc0

def z1022 : W := mkw 0x20a761ddc3b6f84a 0x1020a761ddc3b6f8 0x01ffe3ffc7ffc0c3 0x7301ffe3ffc7ffc0

def z1023 : W := mkw 0x200229fdc092784a 0x3a200229fdc09278 0x200003ffc0003820 0x70200003ffc00038

def z1024 : W := mkw 0xadeefbb980000000 0x3fadeefbb9800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z1025 : W := mkw 0xfde01b7036e02400 0x42fde01b7036e024 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z1026 : W := mkw 0xcb1b16c36d8e2d1c 0xc6cb1b16c36d8e2d 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z1027 : W := mkw 0xfde0097436f03202 0x40fde0097436f032 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z1028 : W := mkw 0x490212c124802400 0x00490212c1248024 0xff9f1fc3ff803f3f 0xdeff9f1fc3ff803f

def z1029 : W := mkw 0xdd411a6477f6fe4e 0x42dd411a6477f6fe 0x9e001c003ffffff4 0x8f9e001c003fffff

def z1030 : W := mkw 0x1658ac2ed85b5b21 0x891658ac2ed85b5b 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z1031 : W := mkw 0x20ae619980000000 0x3520ae6199800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z1032 : W := mkw 0x2bbe7fbb80000000 0x3e2bbe7fbb800000 0x6fffffffc000000f 0xf06fffffffc00000

def z1033 : W := mkw 0xaffeffbb88080110 0xbfaffeffbb880801 0x6fffffffc000000f 0xf06fffffffc00000

def z1034 : W := mkw 0x1650ac2ad84b0900 0x081650ac2ad84b09 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z1035 : W := mkw 0xa6f6edbb80000000 0x3ba6f6edbb800000 0x6fffffffc000000f 0xf06fffffffc00000

def z1036 : W := mkw 0x20023fffc0927f7a 0x1c20023fffc0927f 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z1037 : W := mkw 0x5001004477f63e0e 0x405001004477f63e 0x900000003ffe3fb0 0x0f900000003ffe3f

def z1038 : W := mkw 0xdf589e223c490730 0xafdf589e223c4907 0x8e001c0038000714 0x848e001c00380007

def z1039 : W := mkw 0x8ffdc0000b2d8001 0x818ffdc0000b2d80 0x5fffe00007ffc0cf 0x0b5fffe00007ffc0

def z1040 : W := mkw 0x10a5400013658001 0x4010a54000136580 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z1041 : W := mkw 0x20a7619d8334d042 0x1020a7619d8334d0 0x71ffe3ffc7ffc0cb 0x7b71ffe3ffc7ffc0

def z1042 : W := mkw 0x021b248bc90e0918 0xbc021b248bc90e09 0x001f0003c00e0081 0x11001f0003c00e00

def z1043 : W := mkw 0x5bbd40003f6d8001 0xc05bbd40003f6d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1044 : W := mkw 0x4b1916426d8e2d00 0x804b1916426d8e2d 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z1045 : W := mkw 0xb4e4e93c92719207 0x7bb4e4e93c927192 0x0060e03c0071c040 0x200060e03c0071c0

def z1046 : W := mkw 0x96f5c0001b6d8001 0x4196f5c0001b6d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1047 : W := mkw 0x2f5abfbb80000000 0x3e2f5abfbb800000 0x6fffffffc000000f 0xf06fffffffc00000

def z1048 : W := mkw 0x20a6739980000000 0x3620a67399800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z1049 : W := mkw 0x0210a40ec81b5920 0x080210a40ec81b59 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z1050 : W := mkw 0xb4e4e93c92715226 0x7bb4e4e93c927152 0x0060e03c0071c040 0x200060e03c0071c0

def z1051 : W := mkw 0xa9ae739980000000 0x37a9ae7399800000 0x218f03ffc0000003 0x70218f03ffc00000

def z1052 : W := mkw 0xede01b7424903606 0x02ede01b74249036 0xffe01ffc3f803f3e 0xeeffe01ffc3f803f

def z1053 : W := mkw 0x2bbe619980000000 0x102bbe6199800000 0x6fffe3ffc000000f 0x706fffe3ffc00000

def z1054 : W := mkw 0x20a6e19980000000 0x3920a6e199800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z1055 : W := mkw 0x1650a82cd85b5a00 0x001650a82cd85b5a 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z1056 : W := mkw 0x20a661998000c040 0x1020a661998000c0 0x61ffe3ffc001c04b 0x7061ffe3ffc001c0

def z1057 : W := mkw 0x20a761d983a4a04a 0x1020a761d983a4a0 0x71ffe3ffc7ffc0cb 0x7b71ffe3ffc7ffc0

def z1058 : W := mkw 0xfde81b7436f03616 0xc6fde81b7436f036 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z1059 : W := mkw 0x000100444196f84a 0x00000100444196f8 0x00000000000ff8e0 0x0100000000000ff8

def z1060 : W := mkw 0xfffeffbbbc490724 0x7ffffeffbbbc4907 0xeffffffff800071f 0xf4effffffff80007

def z1061 : W := mkw 0x4b1b96c36d8e2d18 0xad4b1b96c36d8e2d 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z1062 : W := mkw 0xbffeffbb90400000 0x3fbffeffbb904000 0x7ffffffff870000f 0xfc7ffffffff87000

def z1063 : W := mkw 0xdffdc0003f6d8001 0xc1dffdc0003f6d80 0x01ffe00007ffc0c3 0x0301ffe00007ffc0

def z1064 : W := mkw 0xa4e6e19980000000 0x11a4e6e199800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z1065 : W := mkw 0x1001004453f6fa4e 0x401001004453f6fa 0x1000000007fff8e0 0x0b1000000007fff8

def z1066 : W := mkw 0x20a6779b80000000 0x1420a6779b800000 0x61ffffffc000000b 0xf061ffffffc00000

def z1067 : W := mkw 0xfffdc1103f6d8007 0xc3fffdc1103f6d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1068 : W := mkw 0x20023fffc0927f3e 0x0e20023fffc0927f 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z1069 : W := mkw 0x4b1b16c36d8f6d38 0x844b1b16c36d8f6d 0xff9f1fc3ff8fffff 0xdfff9f1fc3ff8fff

def z1070 : W := mkw 0x0650ac2ec81a5900 0x080650ac2ec81a59 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z1071 : W := mkw 0xdffdde223f6d8715 0xc7dffdde223f6d87 0xdffffc003fffc7df 0x8fdffffc003fffc7

def z1072 : W := mkw 0x22b6e59b80000000 0x1822b6e59b800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z1073 : W := mkw 0xeffeffbba4000001 0xffeffeffbba40000 0x6fffffffc000000f 0xf06fffffffc00000

def z1074 : W := mkw 0xade6fbb980000000 0x3bade6fbb9800000 0x6fffffffc000000f 0xf06fffffffc00000

def z1075 : W := mkw 0x3652adffd8db7b6a 0x183652adffd8db7b 0xae001ffff8003f34 0xf4ae001ffff8003f

def z1076 : W := mkw 0x200221ddc0927e4e 0x10200221ddc0927e 0xa00003ffc0003f30 0x70a00003ffc0003f

def z1077 : W := mkw 0x20023fffc0927f26 0x3e20023fffc0927f 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z1078 : W := mkw 0xade21bb100000000 0x02ade21bb1000000 0x6fff1fffc000000f 0xf06fff1fffc00000

def z1079 : W := mkw 0x2bbef79b80000000 0x3d2bbef79b800000 0x6fffffffc000000f 0xf06fffffffc00000

def z1080 : W := mkw 0xdf589e223c490715 0xc7df589e223c4907 0x8e001c0038000714 0x848e001c00380007

def z1081 : W := mkw 0x2ffeffbb80000000 0x1c2ffeffbb800000 0x6fffffffc000000f 0xf06fffffffc00000

def z1082 : W := mkw 0x34e4693c9270d242 0x1034e4693c9270d2 0x0060e03c0071c040 0x200060e03c0071c0

def z1083 : W := mkw 0x20a2019100000000 0x0020a20191000000 0x61ff03ffc000000b 0x7061ff03ffc00000

def z1084 : W := mkw 0x36f6edbb98490320 0x1836f6edbb984903 0xeffffffff800071f 0xf4effffffff80007

def z1085 : W := mkw 0xfde01b7436f03606 0x42fde01b7436f036 0xfff0fffc3ffffffe 0xeffff0fffc3fffff

def z1086 : W := mkw 0x021fe48bc90fc939 0x8d021fe48bc90fc9 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z1087 : W := mkw 0xaffeffbb82208001 0x7faffeffbb822080 0x6fffffffc000000f 0xf06fffffffc00000

def z1088 : W := mkw 0xfde67bb9b4400604 0x52fde67bb9b44006 0xeffffffff800071f 0xf4effffffff80007

def z1089 : W := mkw 0x4b1b12c16d8e2c08 0x804b1b12c16d8e2c 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z1090 : W := mkw 0xabbe7fbb80000000 0x3fabbe7fbb800000 0x6f9f1fffc000000f 0xf06f9f1fffc00000

def z1091 : W := mkw 0x000220cdc092784a 0x10000220cdc09278 0x00000003c0003820 0x1000000003c00038

def z1092 : W := mkw 0x00a760cdc3b6f808 0x0000a760cdc3b6f8 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z1093 : W := mkw 0x1658ac2ed85b5b30 0x8c1658ac2ed85b5b 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z1094 : W := mkw 0x4b1b04c36d8e2908 0x804b1b04c36d8e29 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z1095 : W := mkw 0x80a5400003248001 0x4180a54000032480 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z1096 : W := mkw 0xe9a01b7426b03606 0x42e9a01b7426b036 0xff801ffc3f803f3e 0xeeff801ffc3f803f

def z1097 : W := mkw 0x9ffdc00013658001 0x419ffdc000136580 0x5fffe00007ffc0cf 0x0b5fffe00007ffc0

def z1098 : W := mkw 0x0001004443b6fd5a 0x000001004443b6fd 0x9000000007fffff0 0x0b9000000007ffff

def z1099 : W := mkw 0xe9af53d127a4a419 0xf7e9af53d127a4a4 0x018f03c007800003 0x42018f03c0078000

def z1100 : W := mkw 0xaffabfbb80000000 0x0eaffabfbb800000 0x6fffffffc000000f 0xf06fffffffc00000

def z1101 : W := mkw 0x000760cdc196f848 0x10000760cdc196f8 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z1102 : W := mkw 0x20a67fbb80000000 0x3e20a67fbb800000 0x218f1fffc0000003 0xf0218f1fffc00000

def z1103 : W := mkw 0x221a3fbb80000000 0x3e221a3fbb800000 0x201f1fffc0000001 0xf0201f1fffc00000

def z1104 : W := mkw 0x6900135424903402 0x0069001354249034 0xff801ffc3f803f3e 0xeeff801ffc3f803f

def z1105 : W := mkw 0xbffeffbb92600000 0x7fbffeffbb926000 0x6fffffffc070000f 0xf06fffffffc07000

def z1106 : W := mkw 0x4b1a16c364822d18 0x044b1a16c364822d 0xff9f1fc3ff803f3f 0xdeff9f1fc3ff803f

def z1107 : W := mkw 0xdded400037648001 0xc1dded4000376480 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1108 : W := mkw 0x0f5efeab80000000 0x3d0f5efeab800000 0x6fffffffc000000f 0xf06fffffffc00000

def z1109 : W := mkw 0x00ad400003248001 0x8100ad4000032480 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z1110 : W := mkw 0x20023fffc0927f38 0x3e20023fffc0927f 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z1111 : W := mkw 0x20022dffc092784a 0x1820022dffc09278 0x20001fffc0003820 0xf020001fffc00038

def z1112 : W := mkw 0x021fe48bc90fc921 0xbd021fe48bc90fc9 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z1113 : W := mkw 0xfde0135436f03402 0x40fde0135436f034 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z1114 : W := mkw 0xfde66199b6600000 0x50fde66199b66000 0x7fffe3fffff0000f 0x7e7fffe3fffff000

def z1115 : W := mkw 0xa4e6ffbb80000000 0x3fa4e6ffbb800000 0x61ffffffc000000b 0xf061ffffffc00000

def z1116 : W := mkw 0x69a0135024802400 0x0069a01350248024 0xffe01ffc3f803f3e 0xeeffe01ffc3f803f

def z1117 : W := mkw 0x00a540000b2d8001 0x8000a540000b2d80 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z1118 : W := mkw 0xdde540003f6d8001 0xc0dde540003f6d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1119 : W := mkw 0x20023fffc0927f5e 0x1620023fffc0927f 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z1120 : W := mkw 0x20a6659b80000000 0x3c20a6659b800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z1121 : W := mkw 0x0217648bc90ec948 0x100217648bc90ec9 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z1122 : W := mkw 0x0b1b16c3498e2908 0x040b1b16c3498e29 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z1123 : W := mkw 0xfffeffbbb4400000 0x7ffffeffbbb44000 0x6ffffffff800000f 0xf46ffffffff80000

def z1124 : W := mkw 0xfde45b7436f0b646 0x52fde45b7436f0b6 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z1125 : W := mkw 0x79a0135436f03606 0x4079a0135436f036 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z1126 : W := mkw 0x20a5615cc3b6f802 0x0020a5615cc3b6f8 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z1127 : W := mkw 0x16518c665bfffb6a 0x0816518c665bfffb 0x9e001c003ffffff4 0x8f9e001c003fffff

def z1128 : W := mkw 0xcbbdc0002f2d8001 0xc1cbbdc0002f2d80 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z1129 : W := mkw 0xdf589e223c490734 0xcedf589e223c4907 0x8e001c0038000714 0x848e001c00380007

def z1130 : W := mkw 0x1210240ed85b5b20 0x001210240ed85b5b 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z1131 : W := mkw 0x021fe48bc90fc978 0x9c021fe48bc90fc9 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z1132 : W := mkw 0x0001000001040000 0x0000010000010400 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z1133 : W := mkw 0xbffeffbb90410220 0x3fbffeffbb904102 0x6fffffffc000000f 0xf06fffffffc00000

def z1134 : W := mkw 0xdffdde223f6d8731 0xcddffdde223f6d87 0xdffffc003fffc7df 0x8fdffffc003fffc7

def z1135 : W := mkw 0x69a01b7426b03606 0x0269a01b7426b036 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z1136 : W := mkw 0xfde01b7434d03600 0x02fde01b7434d036 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z1137 : W := mkw 0xdffdd2003f6d8405 0xc3dffdd2003f6d84 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1138 : W := mkw 0xfffeffbbbc490511 0xfffffeffbbbc4905 0xeffffffff800071f 0xf4effffffff80007

def z1139 : W := mkw 0x74e0097436f03606 0x4074e0097436f036 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z1140 : W := mkw 0x6bbe779bac080510 0x946bbe779bac0805 0xeffffffff800071f 0xf4effffffff80007

def z1141 : W := mkw 0xc9a5400027248000 0x40c9a54000272480 0x51ffe00007ffc0cb 0x0b51ffe00007ffc0

def z1142 : W := mkw 0x00022cefc0927b28 0x0800022cefc0927b 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z1143 : W := mkw 0x021b248bc90e4918 0x84021b248bc90e49 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z1144 : W := mkw 0x0213a48bc90f4928 0x080213a48bc90f49 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z1145 : W := mkw 0xaffeffbb82208000 0x3faffeffbb822080 0x6fffffffc071c04f 0xf06fffffffc071c0

def z1146 : W := mkw 0x0005604cc3b6f84a 0x100005604cc3b6f8 0x1000e00007fff8e0 0x0b1000e00007fff8

def z1147 : W := mkw 0x200229fdc0927a4a 0x10200229fdc0927a 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z1148 : W := mkw 0x20023fbb80000000 0x3e20023fbb800000 0x619f1fffc000000b 0xf0619f1fffc00000

def z1149 : W := mkw 0x400100446d9e7d18 0x80400100446d9e7d 0x900000003ffffff0 0x0f900000003fffff

def z1150 : W := mkw 0x200233ddc0927c5a 0x14200233ddc0927c 0x200003ffc0003820 0x70200003ffc00038

def z1151 : W := mkw 0x16502c2ed85a5b00 0x0016502c2ed85a5b 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z1152 : W := mkw 0xabbe779b80000000 0x37abbe779b800000 0x6fffffffc000000f 0xf06fffffffc00000

def z1153 : W := mkw 0xaffe5fb300000000 0x37affe5fb3000000 0x6fff1fffc000000f 0xf06fff1fffc00000

def z1154 : W := mkw 0xaffeffbb8000c040 0x3faffeffbb8000c0 0x6fffffffc001c04f 0xf06fffffffc001c0

def z1155 : W := mkw 0x26feedbb80000000 0x3d26feedbb800000 0x6fffffffc000000f 0xf06fffffffc00000

def z1156 : W := mkw 0xdffdc0003d4d0000 0x81dffdc0003d4d00 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1157 : W := mkw 0xaffeffbb88080000 0x3faffeffbb880800 0x7ffffffff80e008f 0xfd7ffffffff80e00

def z1158 : W := mkw 0xdffdde223f6d8725 0xcbdffdde223f6d87 0xdffffc003fffc7df 0x8fdffffc003fffc7

def z1159 : W := mkw 0xa6feffbb80000000 0x3fa6feffbb800000 0x207fffffc0000001 0xf0207fffffc00000

def z1160 : W := mkw 0x2b1a1fb300000000 0x062b1a1fb3000000 0x6f9f1fffc000000f 0xf06f9f1fffc00000

def z1161 : W := mkw 0xaffeffbb82200006 0x7faffeffbb822000 0x6fffffffc000000f 0xf06fffffffc00000

def z1162 : W := mkw 0xd6fdc0003f6d8001 0xc1d6fdc0003f6d80 0x107fe0003fffc0c1 0x0f107fe0003fffc0

def z1163 : W := mkw 0x4b1b96c36d8f2d38 0x8c4b1b96c36d8f2d 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z1164 : W := mkw 0x4001004467b6fc4e 0x404001004467b6fc 0x1000000007fff8e0 0x0b1000000007fff8

def z1165 : W := mkw 0x0001004443b6fb6a 0x000001004443b6fb 0x9000000007fffff0 0x0b9000000007ffff

def z1166 : W := mkw 0xaf5abfffc092784a 0x3faf5abfffc09278 0x2e001fffc0003824 0xf02e001fffc00038

def z1167 : W := mkw 0xcffdc0002f2c8000 0x81cffdc0002f2c80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1168 : W := mkw 0xbffeffbb98490000 0x3fbffeffbb984900 0x6ffffffff800000f 0xf46ffffffff80000

def z1169 : W := mkw 0xa9ae619980000000 0x11a9ae6199800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z1170 : W := mkw 0x20023fffc0927b6a 0x3e20023fffc0927b 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z1171 : W := mkw 0x8f5abeab80000000 0x2f8f5abeab800000 0x6fffffffc000000f 0xf06fffffffc00000

def z1172 : W := mkw 0x5f5abeeffcdb7f38 0x8c5f5abeeffcdb7f 0xae001ffff8003f34 0xf4ae001ffff8003f

def z1173 : W := mkw 0xdffdd2003f6d8411 0xc5dffdd2003f6d84 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1174 : W := mkw 0x500100447fffff39 0xc0500100447fffff 0x900000003ffffff0 0x0f900000003fffff

def z1175 : W := mkw 0x74401b7436f03606 0x4274401b7436f036 0xfe601ffc3ff03f3c 0xeefe601ffc3ff03f

def z1176 : W := mkw 0x000100444bbef94a 0x00000100444bbef9 0x900000003ffffff0 0x0f900000003fffff

def z1177 : W := mkw 0x20a6619982200000 0x1020a66199822000 0x71ffe3ffc7f0000b 0x7a71ffe3ffc7f000

def z1178 : W := mkw 0x021b248bc90e4938 0x8c021b248bc90e49 0x001f0003c00e0081 0x11001f0003c00e00

def z1179 : W := mkw 0xbffeffbb90400204 0x7fbffeffbb904002 0x6fffffffc000000f 0xf06fffffffc00000

def z1180 : W := mkw 0x4b1b96c36d8f2d19 0x854b1b96c36d8f2d 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z1181 : W := mkw 0xd9ad40003f6d8001 0xc1d9ad40003f6d80 0x51ffe0003fffc0cb 0x0f51ffe0003fffc0

def z1182 : W := mkw 0x20067fbb80000000 0x3e20067fbb800000 0x201fffffc0000001 0xf0201fffffc00000

def z1183 : W := mkw 0x000100444bbff96a 0x00000100444bbff9 0x1000000007fff8e0 0x0b1000000007fff8

def z1184 : W := mkw 0xe9af53d127a4a407 0xf7e9af53d127a4a4 0x018f03c007800003 0x42018f03c0078000

def z1185 : W := mkw 0xdffdde223f6d8511 0xefdffdde223f6d85 0xdffffc003fffc7df 0x8fdffffc003fffc7

def z1186 : W := mkw 0xdde1004477f6f84a 0x40dde1004477f6f8 0x5fe000003ffff8ee 0x0f5fe000003ffff8

def z1187 : W := mkw 0x021ba48bc90e0918 0x8c021ba48bc90e09 0x001fe003c00e0081 0x11001fe003c00e00

def z1188 : W := mkw 0x4b1a16c36c8a2d00 0x044b1a16c36c8a2d 0xff9f1fc3ff8e3fbf 0xdfff9f1fc3ff8e3f

def z1189 : W := mkw 0xdffdc4023f6d8001 0xc1dffdc4023f6d80 0x7ffffc03ffffc0cf 0x9f7ffffc03ffffc0

def z1190 : W := mkw 0xb4e0097412f03206 0x42b4e0097412f032 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z1191 : W := mkw 0xdf5980447ffff84b 0xc1df5980447ffff8 0x1e0000003ffff8e4 0x0f1e0000003ffff8

def z1192 : W := mkw 0xeffeffbbac080000 0xbfeffeffbbac0800 0x6ffffffff800000f 0xf46ffffffff80000

def z1193 : W := mkw 0x16508c26585b1b00 0x0016508c26585b1b 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z1194 : W := mkw 0x16f5cc221b6d8320 0x0816f5cc221b6d83 0xdffffc003fffc7df 0x8fdffffc003fffc7

def z1195 : W := mkw 0xfffeffbbbc480714 0xfffffeffbbbc4807 0xeffffffff800071f 0xf4effffffff80007

def z1196 : W := mkw 0xdffdde223f6d8605 0xefdffdde223f6d86 0xdffffc003fffc7df 0x8fdffffc003fffc7

def z1197 : W := mkw 0x1440086410d03200 0x001440086410d032 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z1198 : W := mkw 0xb4e4e93c9271d227 0x4bb4e4e93c9271d2 0x0060e03c0071c040 0x200060e03c0071c0

def z1199 : W := mkw 0xaffeffbb82200000 0x3faffeffbb822000 0x7fffffffc7f0000f 0xfa7fffffffc7f000

def z1200 : W := mkw 0x400100446d9e3f1e 0x80400100446d9e3f 0x900000003f8e3fb0 0x0f900000003f8e3f

def z1201 : W := mkw 0x69a753d127a4a44a 0x1069a753d127a4a4 0x018f03c007800003 0x42018f03c0078000

def z1202 : W := mkw 0xdffdc00037648000 0x41dffdc000376480 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1203 : W := mkw 0xdffdc0003f6d8001 0xc1dffdc0003f6d80 0xfffffc003fffffff 0x8ffffffc003fffff

def z1204 : W := mkw 0x20a5415443b6f84a 0x1020a5415443b6f8 0x1000000007fff8e0 0x0b1000000007fff8

def z1205 : W := mkw 0xaffefbb980000000 0x13affefbb9800000 0x6fffffffc000000f 0xf06fffffffc00000

def z1206 : W := mkw 0x021fe48bc90fc968 0x3d021fe48bc90fc9 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z1207 : W := mkw 0xdff5c0003f6d8000 0x40dff5c0003f6d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1208 : W := mkw 0x5f5dc0003d4d8001 0x815f5dc0003d4d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1209 : W := mkw 0x165180445bfff84a 0x00165180445bfff8 0x5e70e0003ffff8ec 0x0f5e70e0003ffff8

def z1210 : W := mkw 0xdf591e667ffe3f1e 0xc6df591e667ffe3f 0x9e001c003ffe3fb4 0x8f9e001c003ffe3f

def z1211 : W := mkw 0x1440282cd85b5b20 0x001440282cd85b5b 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z1212 : W := mkw 0xe9a0135426b03406 0x42e9a0135426b034 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z1213 : W := mkw 0xb4e4e93c9271d263 0x59b4e4e93c9271d2 0x0060e03c0071c040 0x200060e03c0071c0

def z1214 : W := mkw 0x02b540000b2c8000 0x0002b540000b2c80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1215 : W := mkw 0x94e5c04453f7f84b 0x4194e5c04453f7f8 0x1060e00007fff8e0 0x0b1060e00007fff8

def z1216 : W := mkw 0xfde4db7436f03606 0x43fde4db7436f036 0xffe0fffc3ff03f3e 0xeeffe0fffc3ff03f

def z1217 : W := mkw 0xa0a761ddc3b6f84a 0x33a0a761ddc3b6f8 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z1218 : W := mkw 0xdffdd2003f6d8401 0xc1dffdd2003f6d84 0xdffffc003fffc7df 0x8fdffffc003fffc7

def z1219 : W := mkw 0xaffedfb300000000 0x07affedfb3000000 0x6fffffffc000000f 0xf06fffffffc00000

def z1220 : W := mkw 0x20a761ddc3b6fb6a 0x1020a761ddc3b6fb 0xf1ffe3ffc7fffffb 0x7bf1ffe3ffc7ffff

def z1221 : W := mkw 0xe9af53d127a4a45a 0xb7e9af53d127a4a4 0x018f03c007800003 0x42018f03c0078000

def z1222 : W := mkw 0x000236cfc0927d18 0x04000236cfc0927d 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z1223 : W := mkw 0x021fe48bc90f4938 0xbd021fe48bc90f49 0x001fe003c00fc0c1 0x11001fe003c00fc0

def z1224 : W := mkw 0xb4e4e93c9271d247 0x53b4e4e93c9271d2 0x0060e03c0071c040 0x200060e03c0071c0

def z1225 : W := mkw 0x20a741d543b6b80a 0x0020a741d543b6b8 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z1226 : W := mkw 0x200225dfc092794a 0x10200225dfc09279 0xa0001fffc0003f30 0xf0a0001fffc0003f

def z1227 : W := mkw 0xdde55a2037648604 0x42dde55a20376486 0xdffffc003fffc7df 0x8fdffffc003fffc7

def z1228 : W := mkw 0x24e6e9b980000000 0x1824e6e9b9800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z1229 : W := mkw 0x200229fdc0927a6a 0x18200229fdc0927a 0x200003ffc0003820 0x70200003ffc00038

def z1230 : W := mkw 0x500100447ffffd5b 0xc0500100447ffffd 0x900000003ffffff0 0x0f900000003fffff

def z1231 : W := mkw 0xeffeffbba4000410 0xbfeffeffbba40004 0x6fffffffc000000f 0xf06fffffffc00000

def z1232 : W := mkw 0xdffdd6023f6d8001 0xc5dffdd6023f6d80 0x5ffffc003fffc0cf 0x8f5ffffc003fffc0

def z1233 : W := mkw 0x500100447fffbf1f 0xc0500100447fffbf 0x900000003ffffff0 0x0f900000003fffff

def z1234 : W := mkw 0xdde01a6436f03600 0x40dde01a6436f036 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z1235 : W := mkw 0xfde09b7436f03606 0x6bfde09b7436f036 0xffe01ffc3ff03f3e 0xeeffe01ffc3ff03f

def z1236 : W := mkw 0xaffef79b80000000 0x15affef79b800000 0x6fffffffc000000f 0xf06fffffffc00000

def z1237 : W := mkw 0x500100447fff7f3e 0xc0500100447fff7f 0x900000003ffffff0 0x0f900000003fffff

def z1238 : W := mkw 0xb4e4e93c9270d246 0x7bb4e4e93c9270d2 0x0060e03c0071c040 0x200060e03c0071c0

def z1239 : W := mkw 0x16518000194d0000 0x0016518000194d00 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1240 : W := mkw 0x49a5400027248000 0x0049a54000272480 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1241 : W := mkw 0x5ffdc0003f6d8000 0x805ffdc0003f6d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1242 : W := mkw 0x1658ac2ed85b5b20 0x2d1658ac2ed85b5b 0xfe70fc3ff87ffffc 0xbdfe70fc3ff87fff

def z1243 : W := mkw 0xaffa9fb300000000 0x2faffa9fb3000000 0x6fff1fffc000000f 0xf06fff1fffc00000

def z1244 : W := mkw 0x1001004453f7f84b 0x401001004453f7f8 0x1000000007fff8e0 0x0b1000000007fff8

def z1245 : W := mkw 0x200e7fbb80000000 0x3f200e7fbb800000 0x200f1fffc0000001 0xf0200f1fffc00000

def z1246 : W := mkw 0x490b16c365862d18 0x84490b16c365862d 0xff8f1fc3ff803f3f 0xdeff8f1fc3ff803f

def z1247 : W := mkw 0xfffeffbbbe698001 0xfffffeffbbbe6980 0x6ffffffff871c04f 0xf46ffffffff871c0

def z1248 : W := mkw 0x500100447fffff6e 0x40500100447fffff 0x900000003ffffff0 0x0f900000003fffff

def z1249 : W := mkw 0xa9a6739980000000 0x12a9a67399800000 0x61ffe3ffc000000b 0x7061ffe3ffc00000

def z1250 : W := mkw 0xfffdc1103f6d8043 0xd1fffdc1103f6d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1251 : W := mkw 0x0bbd400003248000 0x000bbd4000032480 0x5fffe00007ffc0cf 0x0b5fffe00007ffc0

def z1252 : W := mkw 0x20a321ddc3b6780a 0x0020a321ddc3b678 0x71ffe3ffc7fff8eb 0x7b71ffe3ffc7fff8

def z1253 : W := mkw 0xdffdc8203f6d8001 0xc1dffdc8203f6d80 0x7ffffc3c3fffc0cf 0xaf7ffffc3c3fffc0

def z1254 : W := mkw 0xdffdd2003f6d8001 0xe7dffdd2003f6d80 0x5fffe0003fffc0cf 0x0f5fffe0003fffc0

def z1255 : W := mkw 0xfd423bfdf4d27e4e 0x52fd423bfdf4d27e 0xae001ffff8003f34 0xf4ae001ffff8003f

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkA : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z1,z2,z3,z4,z5,z6]),(0,[z0,z1,z7,z2,z3,z4,z6]),(0,[z8,z0,z1,z2,z3,z9,z6]),(0,[z0,z1,z2,z10,z3,z4,z6]),(0,[z0,z1,z2,z11,z3,z4,z6]),(0,[z0,z12,z1,z2,z13,z3,z6]),(0,[z14,z0,z1,z2,z15,z4,z6]),(0,[z0,z1,z16,z2,z3,z4,z6]),(0,[z0,z17,z1,z2,z18,z3,z6]),(0,[z0,z19,z1,z2,z3,z4,z6])],[(0,[z0,z20,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z21,z4,z6]),(0,[z22,z1,z2,z3,z4,z6,z23]),(0,[z24,z0,z25,z1,z2,z4,z6]),(1,[z8,z0,z25,z2,z3,z6])],[(0,[z0,z1,z26,z2,z3,z4,z6]),(1,[z0,z27,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z28,z4,z6]),(0,[z0,z1,z2,z3,z29,z4,z6]),(0,[z24,z30,z0,z1,z3,z4,z6]),(0,[z0,z1,z2,z3,z31,z4,z6])],[(0,[z0,z0,z1,z2,z3,z4,z6]),(0,[z32,z0,z1,z26,z3,z4,z6]),(0,[z33,z0,z1,z2,z3,z4,z6]),(0,[z34,z0,z1,z2,z35,z4,z6]),(0,[z0,z1,z36,z2,z37,z4,z6]),(0,[z0,z1,z2,z38,z3,z4,z6]),(0,[z14,z0,z17,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z39]),(1,[z0,z1,z40,z3,z4,z41])],[(0,[z42,z22,z1,z2,z3,z4,z6]),(0,[z8,z0,z1,z2,z3,z6,z43]),(1,[z0,z1,z2,z44,z3,z6]),(0,[z45,z0,z1,z2,z3,z4,z6])],[(0,[z32,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z35,z4,z6,z46]),(1,[z0,z1,z2,z47,z3,z6]),(0,[z0,z48,z12,z1,z2,z3,z6]),(0,[z0,z1,z49,z2,z3,z4,z6])],[(1,[z50,z0,z1,z2,z3,z6]),(1,[z0,z1,z2,z51,z3,z4]),(0,[z52,z0,z1,z2,z3,z4,z6]),(0,[z53,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z54,z3,z4,z6]),(0,[z55,z56,z0,z1,z2,z4,z6]),(0,[z8,z42,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z57,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z58,z4,z6]),(0,[z0,z12,z1,z2,z37,z3,z6]),(0,[z0,z25,z2,z3,z59,z4,z6]),(0,[z55,z60,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z61,z6])],[(1,[z0,z1,z2,z62,z4,z6]),(0,[z0,z12,z1,z2,z63,z3,z6]),(0,[z22,z0,z12,z1,z2,z3,z6]),(0,[z64,z0,z1,z2,z3,z4,z6]),(0,[z65,z0,z1,z2,z3,z4,z6])],[(0,[z66,z0,z1,z2,z3,z4,z6]),(0,[z67,z0,z12,z1,z2,z3,z6]),(0,[z24,z0,z68,z2,z3,z4,z6]),(0,[z0,z25,z1,z2,z13,z4,z6])],[(0,[z69,z1,z2,z3,z4,z70,z6]),(0,[z0,z1,z2,z3,z4,z71,z6]),(0,[z0,z72,z25,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z73])],[(0,[z74,z0,z1,z2,z3,z75,z6]),(0,[z76,z0,z25,z1,z2,z4,z6]),(0,[z0,z12,z1,z2,z3,z77,z6])],[(0,[z78,z0,z1,z2,z79,z3,z4]),(0,[z0,z1,z2,z3,z4,z80,z6]),(0,[z0,z81,z12,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z6,z82])],[(0,[z22,z69,z1,z2,z3,z4,z6]),(0,[z83,z0,z25,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z84,z4,z6]),(0,[z0,z1,z2,z11,z4,z6,z85]),(0,[z86,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z87,z3,z4,z6]),(0,[z55,z67,z0,z1,z2,z4,z6]),(0,[z55,z0,z1,z2,z88,z4,z6]),(0,[z89,z0,z1,z2,z3,z4,z6]),(0,[z90,z0,z12,z1,z2,z3,z6]),(0,[z0,z1,z2,z91,z3,z4,z6]),(0,[z0,z1,z92,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z93,z4,z6])]],
   [[],[(0,[z55,z0,z1,z26,z2,z4,z6]),(0,[z0,z1,z94,z2,z3,z4,z6]),(1,[z55,z8,z0,z1,z2,z6]),(0,[z95,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z96,z4,z6]),(0,[z97,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z98,z3,z4,z6])],[(0,[z0,z1,z99,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z100,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z101]),(0,[z8,z0,z1,z2,z3,z6,z46]),(0,[z102,z0,z1,z2,z3,z4,z6])],[(0,[z1,z103,z2,z79,z3,z4,z6]),(0,[z104,z0,z1,z2,z35,z4,z6]),(0,[z0,z1,z2,z3,z4,z105,z6]),(0,[z106,z67,z0,z1,z2,z3,z6])],[(0,[z107,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z108,z3,z4]),(0,[z0,z25,z1,z2,z109,z4,z6]),(0,[z0,z1,z2,z110,z3,z4,z6]),(0,[z0,z1,z111,z3,z4,z6,z112]),(1,[z0,z1,z113,z3,z114,z6])],[(0,[z0,z1,z2,z115,z3,z4,z6]),(0,[z0,z1,z2,z3,z9,z4,z6]),(0,[z74,z0,z1,z113,z2,z3,z6]),(0,[z0,z25,z1,z2,z4,z6,z116]),(0,[z0,z1,z2,z117,z3,z4,z6]),(1,[z0,z12,z1,z2,z3,z6]),(0,[z118,z8,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z77,z119,z6])],[(0,[z0,z1,z120,z2,z3,z4,z6]),(0,[z121,z0,z12,z1,z2,z3,z6])],[(0,[z0,z1,z122,z2,z3,z4,z6]),(1,[z34,z1,z2,z63,z4,z6]),(0,[z0,z1,z2,z3,z4,z123,z6]),(0,[z0,z124,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z125,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z6,z126]),(0,[z0,z1,z2,z3,z4,z6,z127]),(0,[z0,z25,z2,z3,z109,z4,z6]),(0,[z0,z1,z2,z3,z128,z4,z6])],[(0,[z0,z1,z2,z129,z3,z4,z6]),(1,[z0,z1,z2,z130,z3,z6]),(0,[z131,z0,z25,z1,z2,z4,z6]),(0,[z0,z1,z132,z2,z3,z4,z6])],[(0,[z0,z1,z133,z2,z3,z4,z6]),(0,[z42,z1,z2,z3,z4,z70,z6]),(0,[z0,z1,z134,z2,z3,z4,z6]),(1,[z0,z17,z1,z2,z18,z6])],[(0,[z0,z135,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z136,z4,z6]),(0,[z137,z0,z1,z2,z3,z4,z116])],[(0,[z138,z0,z1,z2,z3,z4,z6]),(0,[z139,z0,z1,z2,z3,z4,z6]),(0,[z55,z0,z140,z1,z2,z4,z6]),(0,[z55,z0,z1,z141,z2,z4,z6]),(0,[z0,z1,z142,z2,z77,z4,z6]),(0,[z137,z0,z1,z2,z3,z88,z4])],[(0,[z143,z0,z1,z2,z3,z4,z6]),(0,[z8,z30,z0,z1,z2,z3,z6]),(0,[z144,z0,z1,z2,z3,z4,z6]),(0,[z145,z0,z1,z2,z3,z4,z6]),(0,[z14,z0,z1,z2,z146,z4,z6]),(0,[z0,z1,z2,z147,z3,z4,z6]),(0,[z90,z0,z1,z2,z4,z6,z46])],[(0,[z148,z56,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z149]),(0,[z150,z0,z1,z2,z3,z4,z6]),(0,[z8,z22,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z151,z4,z6]),(0,[z0,z12,z1,z1,z2,z3,z6])],[(0,[z24,z0,z1,z37,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z152]),(0,[z0,z1,z2,z153,z3,z4,z6]),(0,[z0,z1,z2,z51,z13,z3,z4]),(0,[z154,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z104,z34,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z155])],[(0,[z34,z0,z1,z2,z63,z4,z6]),(1,[z14,z0,z1,z4,z156,z6]),(0,[z0,z1,z16,z2,z13,z4,z6]),(0,[z157,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z158,z4,z43]),(0,[z0,z140,z1,z2,z3,z6,z116]),(0,[z0,z1,z2,z159,z3,z4,z6])],[(0,[z0,z1,z2,z160,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z161]),(0,[z0,z1,z2,z47,z3,z59,z6]),(1,[z0,z1,z2,z162,z4,z6]),(0,[z0,z1,z146,z3,z4,z156,z6]),(0,[z163,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z164,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z165]),(1,[z166,z1,z2,z3,z4,z6]),(1,[z1,z2,z167,z3,z4,z6]),(0,[z0,z25,z1,z2,z18,z4,z6]),(0,[z55,z90,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z168,z3,z4,z6]),(0,[z0,z1,z3,z169,z4,z6,z43])],[(0,[z0,z1,z170,z2,z3,z4,z6]),(0,[z55,z0,z1,z2,z4,z171,z6]),(0,[z0,z1,z2,z172,z3,z4,z6]),(0,[z0,z1,z2,z3,z173,z4,z6]),(0,[z0,z1,z2,z3,z4,z174,z6])],[(0,[z0,z1,z2,z3,z175,z4,z6]),(0,[z0,z1,z2,z3,z176,z4,z6]),(0,[z55,z0,z1,z177,z2,z4,z6]),(0,[z178,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z179,z3,z4,z6]),(0,[z0,z180,z1,z2,z3,z4,z6])],[(0,[z8,z34,z0,z1,z2,z3,z6]),(0,[z0,z140,z25,z1,z2,z4,z6]),(0,[z0,z1,z2,z18,z3,z4,z6]),(0,[z0,z1,z181,z2,z3,z4,z6])],[(0,[z55,z24,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z182,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z183]),(0,[z137,z0,z1,z40,z3,z4,z6]),(0,[z0,z1,z2,z184,z3,z4,z6]),(0,[z0,z1,z2,z185,z3,z4,z6])]],
   [[(0,[z0,z12,z1,z2,z3,z4,z6]),(0,[z8,z0,z1,z2,z13,z3,z6]),(0,[z0,z1,z2,z186,z3,z4,z6]),(1,[z0,z1,z2,z4,z6,z187]),(0,[z0,z1,z188,z2,z3,z4,z6])],[(0,[z22,z0,z25,z1,z2,z4,z6]),(0,[z0,z1,z2,z189,z3,z4,z6]),(0,[z0,z12,z1,z2,z3,z190,z6]),(0,[z0,z1,z2,z3,z4,z6,z191]),(0,[z90,z0,z1,z2,z158,z4,z6]),(0,[z192,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z193,z2,z3,z4,z6]),(0,[z0,z1,z2,z194,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z70,z6]),(1,[z0,z1,z2,z195,z3,z6]),(0,[z0,z25,z1,z2,z4,z6,z43]),(0,[z55,z0,z1,z2,z4,z6,z85]),(0,[z0,z1,z2,z3,z4,z6,z112]),(0,[z196,z0,z1,z2,z3,z4,z6]),(0,[z76,z0,z1,z2,z3,z6,z46]),(0,[z0,z197,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z198])],[(0,[z0,z1,z2,z199,z3,z4,z6]),(0,[z55,z0,z12,z1,z2,z4,z6]),(0,[z60,z0,z200,z2,z3,z4,z6]),(0,[z0,z201,z1,z2,z3,z4,z6]),(0,[z0,z1,z202,z2,z3,z4,z6])],[(0,[z24,z0,z2,z37,z3,z4,z6]),(0,[z0,z1,z2,z203,z3,z4,z6]),(1,[z0,z1,z2,z3,z123,z6]),(0,[z0,z1,z2,z204,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z205])],[(0,[z139,z55,z0,z1,z2,z4,z6]),(0,[z55,z0,z1,z206,z2,z4,z6]),(0,[z8,z0,z1,z2,z3,z84,z6]),(0,[z0,z207,z1,z2,z3,z4,z6]),(0,[z208,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z209,z3,z4,z6]),(0,[z210,z0,z1,z2,z3,z4,z6]),(0,[z90,z0,z25,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z211,z4,z6]),(0,[z14,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z212,z3,z4,z6])]],
   [[(0,[z24,z213,z0,z1,z3,z4,z6]),(0,[z0,z1,z2,z214,z3,z4,z6]),(0,[z0,z215,z1,z2,z3,z4,z6]),(0,[z8,z0,z1,z2,z37,z3,z6]),(0,[z0,z12,z1,z2,z3,z6,z41]),(0,[z106,z0,z12,z1,z2,z3,z6]),(0,[z0,z1,z2,z216,z3,z4,z6]),(0,[z0,z1,z2,z15,z158,z3,z4]),(0,[z0,z1,z2,z3,z217,z4,z6])],[(0,[z104,z0,z1,z2,z63,z4,z6]),(0,[z8,z0,z1,z2,z63,z3,z6]),(0,[z218,z0,z1,z2,z3,z4,z6]),(0,[z0,z219,z1,z2,z3,z4,z6]),(0,[z0,z68,z177,z2,z3,z4,z6]),(0,[z0,z220,z12,z1,z2,z3,z6]),(0,[z0,z1,z2,z221,z3,z4,z6]),(0,[z0,z1,z2,z222,z3,z4,z6]),(0,[z137,z90,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z223,z4,z6])],[(0,[z0,z224,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z225,z3,z4,z6]),(0,[z55,z8,z0,z1,z2,z4,z6]),(0,[z0,z1,z226,z2,z3,z4,z6]),(0,[z0,z1,z2,z227,z3,z4,z6]),(0,[z0,z17,z1,z2,z228,z4,z6])],[(0,[z229,z0,z1,z2,z3,z4,z6]),(0,[z230,z8,z0,z1,z2,z3,z6]),(0,[z0,z2,z3,z77,z4,z6,z112]),(0,[z0,z1,z2,z3,z231,z4,z6]),(0,[z232,z0,z1,z2,z3,z4,z6])],[(0,[z233,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z234,z4,z6]),(0,[z8,z0,z1,z2,z3,z77,z6]),(0,[z0,z1,z113,z2,z3,z114,z6]),(0,[z106,z0,z1,z2,z3,z114,z6]),(0,[z0,z1,z235,z2,z3,z4,z6])],[(0,[z0,z1,z236,z2,z3,z4,z6]),(0,[z0,z12,z1,z2,z79,z3,z6]),(0,[z0,z1,z2,z237,z3,z4,z6]),(0,[z74,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z13,z238,z4,z6])],[(0,[z0,z239,z25,z1,z2,z4,z6]),(0,[z55,z0,z1,z2,z4,z240,z6]),(0,[z241,z0,z1,z2,z3,z4,z6]),(0,[z106,z8,z0,z1,z2,z3,z6])],[(0,[z148,z0,z177,z2,z3,z4,z6]),(0,[z213,z0,z68,z1,z3,z4,z6]),(0,[z30,z0,z68,z1,z3,z4,z6]),(0,[z0,z1,z242,z2,z3,z4,z6]),(0,[z60,z8,z0,z1,z2,z3,z6]),(0,[z8,z76,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z243,z4,z6])]],
   [[(0,[z0,z1,z2,z62,z3,z4,z6]),(0,[z0,z1,z2,z244,z3,z4,z6]),(0,[z0,z25,z1,z2,z35,z4,z6]),(0,[z34,z0,z12,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z4,z6])],[(0,[z148,z0,z1,z2,z3,z4,z6]),(0,[z0,z2,z245,z79,z3,z4,z6]),(0,[z0,z246,z1,z2,z3,z4,z6]),(0,[z0,z17,z25,z1,z2,z4,z6]),(0,[z0,z12,z1,z40,z2,z3,z6]),(0,[z0,z1,z141,z2,z146,z4,z6]),(1,[z0,z1,z2,z3,z4,z247])],[(0,[z0,z1,z2,z3,z4,z248,z6]),(0,[z249,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z4,z250,z6]),(0,[z0,z12,z1,z2,z158,z3,z6])],[(0,[z0,z25,z1,z2,z4,z6,z251]),(0,[z252,z0,z1,z2,z3,z4,z6])],[(0,[z0,z12,z69,z1,z2,z3,z6]),(1,[z1,z2,z3,z4,z253,z6]),(0,[z60,z0,z2,z3,z77,z4,z6])],[(0,[z0,z254,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z255,z6]),(0,[z0,z1,z2,z3,z4,z6,z256]),(0,[z0,z1,z257,z2,z3,z4,z6]),(0,[z0,z1,z177,z2,z195,z3,z6]),(1,[z0,z1,z2,z258,z3,z6]),(0,[z137,z0,z1,z2,z3,z4,z6]),(0,[z76,z0,z1,z2,z3,z93,z6]),(0,[z0,z1,z2,z259,z3,z4,z6])],[(0,[z56,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z260,z2,z3,z4,z6]),(0,[z0,z1,z2,z261,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z262,z6]),(0,[z0,z1,z2,z263,z3,z4,z6])]],
   [[(0,[z213,z0,z12,z1,z2,z3,z6]),(0,[z0,z1,z2,z264,z3,z4,z6]),(0,[z30,z0,z12,z1,z2,z3,z6]),(0,[z0,z1,z2,z63,z4,z6,z46]),(0,[z0,z1,z2,z265,z3,z4,z6]),(0,[z0,z12,z25,z1,z2,z3,z6]),(1,[z0,z1,z2,z11,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z266]),(0,[z50,z0,z1,z2,z3,z77,z6]),(0,[z0,z1,z2,z267,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z41])],[(0,[z0,z1,z2,z3,z4,z268,z6]),(0,[z269,z0,z1,z2,z3,z4,z6]),(0,[z0,z25,z1,z2,z4,z114,z6]),(0,[z0,z12,z1,z2,z3,z93,z6]),(0,[z0,z1,z113,z2,z13,z3,z6]),(0,[z106,z0,z1,z2,z13,z3,z6])],[(1,[z0,z1,z2,z3,z270,z6]),(0,[z0,z1,z2,z3,z4,z271,z6]),(0,[z0,z12,z1,z2,z3,z75,z6]),(0,[z8,z0,z1,z2,z3,z70,z6]),(0,[z0,z1,z2,z3,z4,z272,z6]),(0,[z0,z1,z2,z273,z3,z4,z6]),(0,[z8,z0,z1,z2,z3,z6,z112]),(0,[z0,z1,z2,z3,z4,z6,z187])],[(0,[z0,z274,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z264,z3,z6]),(1,[z0,z1,z2,z3,z6,z205])],[(1,[z8,z0,z12,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z275,z6]),(0,[z276,z0,z1,z2,z3,z4,z6])],[(0,[z213,z69,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z277,z3,z4,z6]),(0,[z278,z0,z1,z2,z3,z4,z6]),(0,[z76,z0,z1,z2,z3,z4,z116])],[(0,[z24,z0,z1,z40,z3,z4,z6]),(0,[z279,z0,z1,z2,z3,z4,z6]),(0,[z8,z0,z1,z1,z2,z3,z6])],[(0,[z0,z1,z280,z2,z3,z4,z6]),(0,[z74,z1,z2,z3,z9,z4,z6]),(0,[z74,z55,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z281,z3,z4,z6]),(0,[z282,z0,z1,z2,z3,z4,z6]),(0,[z0,z25,z1,z2,z59,z4,z6]),(0,[z55,z0,z1,z2,z4,z6,z283]),(0,[z55,z0,z1,z2,z109,z4,z6]),(0,[z0,z1,z2,z77,z4,z6,z284]),(0,[z0,z1,z2,z285,z3,z4,z6])]],
   [[(0,[z0,z286,z1,z26,z2,z3,z6]),(0,[z104,z0,z12,z1,z2,z3,z6]),(0,[z241,z55,z0,z1,z2,z4,z6]),(0,[z55,z0,z1,z2,z4,z6,z116]),(1,[z252,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z287,z6])],[(0,[z0,z69,z1,z2,z3,z4,z6]),(0,[z0,z140,z12,z1,z2,z3,z6]),(0,[z0,z1,z2,z288,z3,z4,z6])],[(0,[z289,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z108,z3,z4,z6]),(0,[z0,z1,z141,z146,z3,z4,z6]),(0,[z0,z290,z1,z2,z3,z4,z6])],[(0,[z148,z55,z0,z1,z2,z4,z6]),(0,[z8,z213,z0,z1,z2,z3,z6]),(0,[z0,z291,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z292]),(0,[z0,z1,z2,z3,z4,z293,z6]),(0,[z55,z0,z68,z1,z2,z4,z6]),(0,[z0,z12,z1,z113,z2,z3,z6]),(0,[z0,z1,z141,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z294,z6]),(0,[z0,z1,z295,z2,z3,z4,z6]),(0,[z0,z1,z296,z2,z3,z4,z6]),(0,[z0,z1,z297,z2,z3,z4,z6]),(0,[z0,z1,z298,z2,z3,z4,z6]),(0,[z0,z299,z1,z2,z3,z4,z6]),(0,[z60,z0,z1,z2,z3,z77,z4]),(0,[z300,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z40,z3,z4,z6,z41]),(0,[z0,z301,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z228,z4,z6,z46])],[(0,[z0,z1,z2,z264,z79,z3,z6]),(0,[z22,z0,z1,z2,z3,z4,z23]),(0,[z55,z0,z1,z2,z146,z4,z6]),(0,[z0,z1,z2,z3,z4,z302,z6])],[(0,[z303,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z177,z2,z4,z250,z6]),(0,[z0,z1,z2,z3,z4,z6,z304]),(0,[z8,z305,z0,z1,z2,z3,z6]),(0,[z0,z140,z1,z40,z2,z3,z4])],[(0,[z306,z0,z1,z2,z3,z4,z6]),(0,[z307,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z308,z6]),(0,[z106,z0,z25,z1,z2,z4,z6]),(0,[z8,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z309,z2,z3,z4,z6]),(0,[z0,z310,z1,z2,z3,z4,z6])],[(1,[z56,z69,z2,z3,z4,z6]),(0,[z22,z0,z1,z40,z2,z3,z4]),(0,[z311,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z312,z6]),(0,[z0,z25,z1,z313,z2,z4,z6]),(0,[z60,z0,z25,z1,z2,z4,z6]),(0,[z0,z1,z2,z314,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z315,z6]),(1,[z137,z0,z1,z3,z88,z4])],[(0,[z0,z1,z2,z3,z4,z6,z316]),(0,[z0,z1,z2,z3,z4,z75,z6]),(0,[z0,z200,z1,z2,z3,z4,z6]),(0,[z0,z17,z1,z141,z2,z4,z6]),(0,[z0,z1,z317,z2,z3,z4,z6])],[(0,[z56,z0,z1,z2,z3,z294,z6]),(0,[z0,z318,z1,z2,z3,z4,z6]),(0,[z22,z0,z1,z2,z3,z4,z70]),(1,[z0,z319,z1,z2,z3,z6]),(0,[z0,z12,z1,z2,z3,z6,z155]),(0,[z0,z320,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z136,z4,z6,z112]),(1,[z0,z321,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z322,z4,z6]),(0,[z0,z1,z2,z3,z323,z4,z6])],[(1,[z0,z1,z260,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z324,z156]),(0,[z325,z0,z1,z2,z3,z4,z6]),(0,[z76,z0,z140,z1,z2,z3,z4])],[(1,[z67,z1,z2,z3,z75,z6]),(0,[z326,z0,z1,z2,z3,z4,z6]),(0,[z166,z1,z2,z37,z3,z4,z6]),(0,[z0,z25,z1,z2,z37,z4,z6])],[(0,[z0,z25,z1,z2,z63,z4,z6]),(0,[z0,z327,z1,z2,z3,z4,z6]),(0,[z55,z0,z1,z2,z18,z4,z6]),(0,[z0,z140,z1,z2,z3,z93,z4])],[(0,[z148,z0,z69,z2,z3,z4,z6]),(0,[z328,z0,z1,z2,z3,z4,z6]),(0,[z55,z104,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z329,z3,z4,z6]),(1,[z0,z327,z1,z2,z3,z6]),(0,[z0,z12,z2,z3,z109,z4,z6]),(1,[z60,z0,z2,z3,z77,z4]),(0,[z90,z0,z1,z40,z2,z3,z4]),(0,[z0,z17,z1,z2,z3,z6,z46]),(0,[z0,z1,z2,z3,z169,z4,z6])]],
   [[(0,[z69,z1,z103,z2,z3,z4,z6]),(0,[z34,z0,z25,z1,z2,z4,z6]),(0,[z0,z1,z330,z2,z3,z4,z6]),(0,[z8,z0,z1,z2,z3,z6,z41])],[(0,[z331,z0,z1,z2,z3,z4,z6]),(0,[z14,z0,z1,z3,z4,z156,z6])],[(0,[z0,z1,z2,z332,z3,z4,z6]),(0,[z0,z1,z2,z333,z3,z4,z6]),(0,[z334,z0,z25,z1,z2,z4,z6]),(0,[z8,z137,z0,z1,z2,z3,z6]),(0,[z0,z12,z200,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z119,z6]),(0,[z0,z1,z2,z3,z4,z335,z6])],[(0,[z0,z1,z2,z3,z336,z4,z6]),(0,[z0,z1,z2,z337,z3,z4,z6]),(0,[z338,z0,z1,z2,z3,z4,z6]),(0,[z14,z0,z1,z40,z3,z4,z6]),(0,[z339,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z88,z4,z6])],[(0,[z340,z0,z1,z26,z2,z4,z6]),(0,[z0,z1,z2,z341,z3,z4,z6]),(0,[z305,z0,z1,z2,z3,z4,z6]),(0,[z342,z0,z1,z2,z3,z4,z6]),(0,[z50,z0,z1,z2,z3,z4,z6]),(0,[z90,z0,z1,z2,z15,z4,z6])],[(0,[z56,z0,z69,z2,z3,z4,z6]),(0,[z8,z0,z1,z2,z79,z3,z6]),(0,[z0,z1,z343,z2,z3,z4,z6]),(0,[z67,z0,z1,z2,z3,z75,z6]),(0,[z0,z12,z1,z2,z3,z70,z6]),(0,[z24,z0,z1,z2,z3,z4,z6]),(0,[z55,z0,z1,z2,z4,z6,z43]),(0,[z0,z12,z1,z2,z3,z6,z112])],[(0,[z0,z1,z2,z109,z4,z6,z344]),(0,[z0,z321,z1,z2,z3,z6,z112]),(0,[z0,z345,z1,z2,z3,z4,z6])],[(0,[z55,z42,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z346,z3,z4,z6]),(0,[z0,z319,z1,z2,z37,z3,z6]),(0,[z0,z68,z1,z40,z3,z4,z6]),(0,[z55,z0,z1,z2,z3,z4,z6]),(0,[z90,z0,z17,z1,z2,z4,z6])]],
   [[(0,[z213,z0,z25,z1,z2,z4,z6]),(0,[z347,z0,z1,z2,z3,z4,z6]),(0,[z30,z0,z25,z1,z2,z4,z6]),(0,[z0,z25,z1,z2,z4,z156,z6]),(0,[z0,z1,z2,z3,z4,z348,z6]),(0,[z349,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z350,z6]),(0,[z351,z0,z1,z2,z79,z3,z6]),(0,[z0,z1,z2,z352,z3,z4,z6]),(0,[z8,z0,z1,z40,z2,z3,z6]),(0,[z0,z1,z2,z353,z3,z4,z6])],[(1,[z0,z1,z2,z3,z294,z6]),(0,[z60,z42,z0,z1,z2,z3,z4]),(0,[z0,z1,z177,z2,z3,z4,z6]),(0,[z8,z0,z1,z2,z158,z3,z6]),(0,[z8,z0,z2,z3,z4,z6,z85]),(0,[z354,z1,z2,z3,z4,z6,z112]),(0,[z0,z355,z1,z2,z3,z4,z6])],[(1,[z8,z0,z2,z117,z3,z6]),(1,[z8,z0,z2,z3,z6,z85]),(0,[z0,z12,z1,z2,z3,z356,z6]),(0,[z0,z1,z2,z3,z190,z4,z6]),(0,[z60,z0,z1,z2,z3,z4,z112]),(0,[z0,z1,z2,z15,z3,z4,z6]),(0,[z0,z1,z2,z3,z357,z4,z6])],[(0,[z0,z1,z2,z358,z3,z4,z6]),(0,[z8,z0,z69,z1,z2,z3,z6]),(0,[z359,z0,z1,z2,z3,z4,z6]),(0,[z360,z0,z1,z2,z3,z4,z6]),(0,[z0,z12,z1,z361,z2,z3,z6]),(0,[z362,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z363,z2,z3,z4,z6]),(0,[z0,z1,z2,z130,z37,z3,z6]),(0,[z0,z1,z2,z364,z3,z4,z6])],[(0,[z0,z1,z365,z2,z3,z4,z6])],[(1,[z0,z1,z2,z3,z312,z6]),(0,[z0,z1,z2,z366,z3,z4,z6]),(0,[z0,z12,z1,z2,z367,z3,z6])]],
   [[(0,[z104,z0,z25,z1,z2,z4,z6]),(1,[z0,z12,z25,z1,z2,z6]),(0,[z8,z0,z25,z1,z2,z3,z6]),(0,[z0,z1,z368,z2,z3,z4,z6]),(0,[z76,z0,z1,z2,z3,z4,z6])],[(0,[z369,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z370,z2,z3,z4,z6]),(0,[z0,z1,z2,z371,z3,z4,z6]),(0,[z372,z0,z1,z2,z3,z4,z6]),(0,[z8,z0,z1,z2,z3,z93,z6]),(0,[z0,z1,z2,z3,z4,z6,z373])],[(1,[z351,z0,z1,z2,z3,z6]),(0,[z8,z0,z1,z2,z3,z75,z6]),(1,[z22,z1,z2,z3,z4,z23]),(0,[z0,z1,z2,z374,z3,z4,z6]),(0,[z83,z0,z1,z2,z3,z4,z6]),(0,[z375,z0,z12,z1,z2,z3,z6]),(0,[z0,z376,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z377,z3,z4,z6]),(0,[z0,z1,z2,z93,z4,z6,z187])],[(0,[z378,z0,z1,z2,z3,z4,z6]),(0,[z0,z25,z1,z1,z2,z4,z6]),(0,[z0,z1,z379,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z93,z6,z116])],[(1,[z0,z1,z380,z2,z4,z6]),(0,[z381,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z382,z6]),(0,[z0,z321,z1,z2,z3,z4,z6])],[(0,[z0,z27,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z383,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z384]),(0,[z385,z0,z1,z2,z3,z4,z6]),(0,[z338,z55,z0,z1,z2,z4,z6]),(0,[z0,z12,z1,z2,z15,z3,z6]),(0,[z386,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z387])],[(1,[z388,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z389,z3,z4,z6]),(0,[z0,z390,z1,z2,z3,z4,z6]),(1,[z391,z0,z1,z2,z3,z4]),(0,[z391,z0,z1,z2,z3,z4,z6]),(1,[z8,z0,z25,z1,z2,z6]),(0,[z0,z1,z2,z3,z392,z4,z6])],[(0,[z393,z0,z1,z2,z3,z4,z6]),(0,[z0,z12,z1,z2,z3,z6,z23]),(2,[z8,z0,z25,z2,z6]),(0,[z394,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z395])]],
   [[(0,[z0,z1,z2,z3,z4,z6,z396]),(0,[z0,z1,z2,z3,z4,z171,z6]),(0,[z0,z12,z17,z1,z2,z3,z6]),(0,[z0,z397,z1,z2,z3,z4,z6])],[(1,[z398,z0,z1,z2,z3,z4]),(0,[z34,z0,z1,z141,z2,z4,z6]),(0,[z0,z25,z1,z2,z273,z4,z6]),(0,[z55,z55,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z399,z6]),(0,[z0,z1,z2,z400,z3,z4,z6])],[(0,[z401,z0,z1,z2,z3,z4,z6]),(0,[z22,z0,z200,z1,z2,z3,z4]),(0,[z0,z1,z402,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z403,z4,z6]),(0,[z8,z0,z25,z2,z3,z4,z6]),(0,[z60,z137,z0,z1,z2,z3,z4])],[(0,[z0,z1,z404,z2,z3,z4,z6]),(0,[z30,z1,z103,z2,z3,z4,z6]),(0,[z8,z0,z1,z113,z2,z3,z6])],[(0,[z0,z1,z380,z26,z2,z4,z6]),(0,[z0,z1,z2,z405,z3,z4,z6]),(0,[z0,z25,z1,z2,z77,z4,z6]),(0,[z55,z0,z1,z2,z4,z114,z6]),(0,[z60,z0,z12,z1,z2,z3,z6]),(0,[z0,z1,z113,z3,z4,z114,z6]),(0,[z0,z1,z2,z406,z3,z4,z6]),(0,[z0,z407,z1,z2,z3,z4,z6])],[(0,[z131,z0,z1,z2,z3,z4,z6]),(0,[z55,z30,z0,z1,z2,z4,z6]),(0,[z0,z408,z1,z2,z3,z4,z6]),(0,[z42,z137,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z18,z4,z6,z46])],[(0,[z0,z1,z2,z409,z3,z4,z6]),(0,[z74,z0,z12,z1,z2,z3,z6]),(0,[z55,z22,z0,z1,z2,z4,z6]),(0,[z0,z68,z1,z2,z3,z4,z6]),(0,[z8,z0,z1,z410,z2,z3,z6])],[(0,[z148,z213,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z411,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z412,z6]),(0,[z42,z0,z12,z1,z2,z3,z6]),(0,[z0,z25,z1,z2,z413,z4,z6]),(1,[z0,z124,z1,z2,z4,z6]),(0,[z0,z1,z2,z414,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z415,z3,z4,z6]),(0,[z416,z0,z1,z2,z3,z4,z6]),(0,[z8,z0,z1,z2,z3,z348,z6]),(0,[z0,z417,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z418,z6]),(0,[z60,z22,z0,z1,z2,z3,z4]),(0,[z60,z0,z1,z40,z2,z3,z4]),(0,[z0,z1,z2,z419,z3,z4,z6]),(0,[z420,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z6,z116,z46]),(0,[z0,z1,z2,z3,z4,z421,z6])],[(0,[z55,z0,z1,z2,z59,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z422]),(0,[z0,z1,z2,z18,z228,z3,z6]),(0,[z423,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z424,z2,z93,z4,z6])],[(0,[z148,z1,z26,z2,z3,z4,z6]),(0,[z0,z1,z425,z2,z3,z4,z6]),(0,[z0,z1,z177,z2,z3,z312,z6]),(0,[z0,z25,z1,z2,z4,z6,z46]),(0,[z369,z55,z0,z1,z2,z4,z6]),(0,[z8,z0,z426,z1,z2,z3,z6]),(0,[z0,z12,z1,z427,z2,z3,z6]),(0,[z14,z0,z1,z141,z3,z4,z6])],[(0,[z74,z8,z0,z1,z2,z3,z6]),(0,[z42,z0,z1,z40,z2,z3,z4]),(0,[z0,z12,z1,z2,z228,z3,z6]),(0,[z0,z428,z2,z3,z4,z6,z46])],[(0,[z429,z0,z1,z2,z3,z4,z6]),(0,[z0,z12,z1,z103,z2,z3,z6]),(0,[z0,z1,z430,z2,z3,z4,z6]),(0,[z0,z1,z431,z2,z3,z4,z6]),(0,[z378,z55,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z432,z4,z6])],[(1,[z213,z1,z79,z3,z4,z6]),(0,[z55,z34,z0,z1,z2,z4,z6]),(0,[z42,z0,z1,z2,z3,z4,z70]),(0,[z0,z327,z1,z2,z3,z59,z6]),(0,[z0,z1,z2,z433,z4,z6,z112]),(0,[z0,z1,z2,z434,z3,z4,z6])],[(0,[z0,z1,z380,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z435,z6]),(0,[z0,z1,z2,z3,z4,z6,z23]),(0,[z0,z319,z1,z2,z3,z4,z6]),(0,[z137,z0,z12,z1,z2,z3,z6]),(0,[z0,z1,z141,z2,z4,z156,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z436,z6]),(0,[z0,z1,z260,z26,z3,z4,z6]),(0,[z437,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z438,z2,z3,z4,z6]),(0,[z55,z0,z1,z2,z13,z4,z6]),(0,[z0,z1,z2,z3,z439,z4,z6])],[(0,[z104,z0,z1,z141,z2,z4,z6]),(0,[z0,z440,z1,z2,z3,z4,z6]),(0,[z55,z0,z25,z2,z3,z4,z6]),(0,[z249,z8,z0,z1,z2,z3,z6]),(0,[z8,z0,z1,z141,z2,z3,z6]),(0,[z8,z0,z140,z1,z2,z3,z6]),(0,[z0,z48,z1,z2,z3,z4,z6]),(0,[z441,z0,z1,z2,z3,z4,z6])],[(0,[z388,z0,z1,z2,z3,z4,z6]),(0,[z388,z0,z2,z79,z3,z4,z6]),(0,[z0,z25,z1,z2,z79,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z442]),(0,[z8,z0,z200,z1,z2,z3,z6]),(0,[z0,z1,z2,z18,z3,z6,z116])],[(0,[z0,z1,z443,z2,z3,z4,z6]),(1,[z0,z1,z36,z2,z4,z6]),(0,[z0,z1,z444,z2,z3,z4,z6]),(1,[z0,z200,z2,z3,z4,z112]),(0,[z0,z1,z2,z445,z3,z4,z6]),(0,[z0,z1,z446,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z447,z6]),(0,[z137,z22,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z3,z4,z6,z448]),(0,[z0,z1,z2,z449,z3,z4,z6])],[(0,[z56,z69,z1,z2,z3,z4,z6]),(0,[z22,z0,z1,z2,z3,z4,z6]),(0,[z55,z106,z0,z1,z2,z4,z6])],[(0,[z67,z0,z1,z2,z3,z4,z6]),(0,[z0,z25,z1,z40,z2,z4,z6])],[(0,[z0,z1,z2,z3,z450,z4,z6]),(0,[z0,z25,z1,z2,z158,z4,z6]),(0,[z131,z55,z0,z1,z2,z4,z6]),(0,[z451,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z452,z6]),(1,[z0,z1,z2,z3,z93,z116])]],
   [[(0,[z453,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z454,z2,z3,z4,z6]),(0,[z78,z0,z1,z2,z3,z4,z6]),(0,[z455,z0,z1,z2,z3,z4,z6]),(0,[z0,z456,z1,z2,z3,z4,z6]),(0,[z55,z0,z1,z2,z37,z4,z6]),(0,[z0,z68,z1,z177,z3,z4,z6]),(1,[z0,z1,z141,z146,z4,z6]),(0,[z0,z1,z2,z457,z3,z4,z6])],[(0,[z0,z25,z69,z1,z2,z4,z6]),(1,[z78,z0,z1,z2,z3,z4]),(0,[z55,z0,z1,z2,z63,z4,z6]),(0,[z55,z0,z1,z2,z458,z4,z6]),(1,[z354,z1,z2,z3,z4,z6]),(0,[z0,z459,z1,z2,z3,z4,z6])],[(0,[z8,z0,z1,z177,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z6,z460])],[(0,[z0,z461,z1,z2,z3,z4,z6]),(0,[z90,z0,z1,z2,z3,z4,z6]),(0,[z90,z0,z1,z2,z15,z3,z4])],[(0,[z0,z17,z1,z2,z18,z4,z6])],[(0,[z148,z22,z1,z2,z3,z4,z6]),(0,[z0,z25,z25,z1,z2,z4,z6]),(1,[z8,z0,z25,z2,z4,z6]),(0,[z64,z0,z12,z1,z2,z3,z6]),(0,[z0,z1,z40,z2,z3,z4,z41]),(0,[z0,z1,z2,z3,z462,z4,z6]),(0,[z463,z0,z1,z2,z3,z4,z6]),(0,[z464,z0,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z465,z6]),(0,[z8,z0,z1,z2,z117,z3,z6]),(0,[z0,z12,z1,z2,z3,z88,z6]),(0,[z466,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z467,z4,z6]),(0,[z0,z1,z40,z2,z158,z3,z4])],[(0,[z0,z1,z2,z3,z4,z6,z468]),(0,[z0,z1,z2,z3,z469,z4,z6]),(0,[z0,z1,z2,z3,z470,z4,z6]),(0,[z55,z76,z0,z1,z2,z4,z6])]],
   [[(0,[z0,z25,z1,z2,z4,z75,z6]),(0,[z0,z25,z1,z2,z93,z4,z6]),(0,[z471,z0,z1,z2,z3,z4,z6])],[(1,[z0,z1,z2,z3,z4,z6]),(0,[z0,z12,z1,z26,z2,z3,z6]),(0,[z104,z14,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z472,z4,z6]),(0,[z14,z34,z0,z1,z2,z4,z6]),(0,[z8,z14,z0,z1,z2,z3,z6]),(1,[z0,z1,z3,z473,z4,z6]),(0,[z474,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z475,z4,z6])],[(0,[z121,z0,z1,z2,z3,z4,z6]),(0,[z67,z1,z2,z3,z4,z75,z6]),(0,[z0,z1,z2,z476,z3,z4,z6]),(0,[z0,z2,z117,z3,z59,z4,z6]),(0,[z0,z1,z477,z2,z3,z4,z6]),(1,[z0,z12,z2,z3,z109,z6]),(0,[z0,z1,z2,z3,z478,z4,z6]),(0,[z0,z1,z2,z158,z3,z6,z205]),(0,[z0,z1,z2,z3,z4,z479,z6])],[(0,[z0,z1,z2,z3,z4,z480,z6]),(0,[z0,z25,z1,z2,z100,z4,z6]),(0,[z0,z12,z1,z2,z3,z59,z6]),(0,[z0,z1,z2,z3,z4,z6,z283]),(0,[z55,z0,z1,z2,z4,z156,z6]),(0,[z0,z1,z2,z3,z109,z4,z6])],[(0,[z0,z1,z2,z481,z3,z4,z6]),(0,[z229,z0,z25,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z116])],[(0,[z8,z0,z1,z2,z15,z3,z6]),(0,[z0,z1,z2,z3,z4,z482,z6]),(1,[z0,z1,z2,z483,z4,z6]),(0,[z0,z17,z1,z2,z3,z4,z6])],[(0,[z74,z0,z25,z1,z2,z4,z6]),(0,[z0,z25,z1,z2,z9,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z484]),(1,[z0,z1,z2,z238,z4,z6]),(0,[z0,z1,z2,z485,z3,z4,z6])],[(0,[z486,z0,z1,z2,z3,z4,z6]),(0,[z351,z0,z1,z2,z3,z4,z6]),(0,[z8,z0,z1,z2,z3,z6,z23]),(0,[z42,z0,z25,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z250,z6]),(0,[z0,z1,z2,z487,z3,z4,z6]),(0,[z488,z0,z1,z2,z3,z4,z6])]],
   [[(1,[z148,z26,z2,z3,z4,z6]),(0,[z0,z25,z1,z113,z2,z4,z6]),(0,[z8,z0,z17,z1,z2,z3,z6])],[(1,[z0,z1,z120,z2,z3,z4]),(0,[z0,z12,z1,z2,z3,z35,z6]),(1,[z24,z0,z37,z3,z4,z6]),(0,[z489,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z490,z6]),(0,[z76,z0,z140,z1,z2,z3,z6])],[(0,[z491,z0,z1,z2,z3,z4,z6]),(0,[z56,z0,z26,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z492]),(0,[z493,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z141,z2,z4,z6,z46]),(0,[z0,z1,z2,z3,z494,z4,z6])],[(0,[z0,z1,z2,z3,z495,z4,z6]),(0,[z0,z1,z2,z496,z3,z4,z6]),(0,[z0,z1,z402,z2,z37,z4,z6]),(0,[z0,z12,z1,z2,z3,z109,z6]),(0,[z0,z1,z2,z3,z497,z4,z6])],[(0,[z56,z0,z1,z2,z58,z4,z6]),(0,[z0,z1,z2,z3,z498,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z499]),(1,[z0,z1,z2,z214,z3,z4]),(0,[z0,z1,z2,z3,z500,z4,z6]),(0,[z0,z12,z1,z141,z2,z3,z6])],[(0,[z0,z1,z2,z3,z501,z4,z6]),(0,[z0,z1,z2,z3,z502,z4,z6]),(1,[z0,z1,z2,z3,z503,z6]),(1,[z0,z1,z16,z2,z4,z6]),(0,[z0,z1,z2,z158,z3,z4,z6])],[(0,[z504,z0,z1,z2,z3,z4,z6]),(0,[z505,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z10,z4,z6]),(0,[z55,z0,z1,z1,z2,z4,z6]),(0,[z0,z1,z146,z3,z88,z4,z6]),(0,[z0,z1,z2,z3,z506,z4,z6])],[(0,[z137,z0,z25,z1,z2,z4,z6]),(1,[z76,z0,z140,z1,z2,z3]),(0,[z0,z1,z507,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z508,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z509,z6]),(0,[z55,z0,z12,z1,z2,z3,z6]),(0,[z510,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z511,z6]),(0,[z0,z1,z512,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z513]),(0,[z0,z514,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z515,z3,z4,z6]),(0,[z106,z0,z1,z13,z3,z4,z6]),(0,[z137,z0,z1,z3,z88,z4,z6])],[(0,[z0,z1,z2,z516,z3,z4,z6]),(0,[z34,z1,z2,z63,z3,z4,z6]),(0,[z74,z0,z1,z2,z3,z9,z6]),(0,[z0,z1,z2,z108,z37,z3,z4]),(0,[z0,z2,z117,z3,z109,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z247])],[(0,[z148,z1,z2,z3,z4,z70,z6]),(0,[z213,z1,z2,z79,z3,z4,z6]),(0,[z55,z213,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z517,z4,z6]),(1,[z55,z0,z1,z2,z4,z6]),(0,[z342,z8,z0,z1,z2,z3,z6]),(0,[z518,z0,z1,z2,z3,z4,z6]),(0,[z0,z519,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z520])],[(0,[z1,z2,z3,z9,z4,z75,z6]),(0,[z1,z2,z167,z37,z3,z4,z6]),(1,[z0,z1,z402,z2,z4,z6]),(0,[z521,z0,z1,z2,z3,z4,z6]),(0,[z8,z0,z1,z2,z228,z3,z6]),(0,[z0,z1,z3,z88,z4,z6,z41]),(0,[z0,z1,z2,z3,z4,z6,z522]),(0,[z0,z1,z2,z15,z4,z6,z43])],[(0,[z8,z0,z1,z103,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z6,z523]),(0,[z524,z0,z1,z2,z3,z4,z6]),(0,[z0,z12,z1,z177,z2,z3,z6]),(1,[z0,z1,z142,z2,z4,z6]),(0,[z0,z1,z525,z2,z3,z4,z6])],[(0,[z0,z25,z1,z141,z2,z4,z6]),(0,[z55,z8,z0,z1,z2,z3,z6]),(0,[z138,z8,z0,z1,z2,z3,z6]),(0,[z14,z0,z1,z2,z4,z156,z6]),(0,[z0,z1,z141,z2,z158,z4,z6])],[(0,[z0,z1,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z270,z4,z6]),(0,[z67,z0,z1,z2,z526,z4,z6]),(0,[z0,z1,z2,z3,z4,z527,z6]),(0,[z55,z0,z1,z2,z77,z4,z6]),(1,[z0,z1,z2,z433,z4,z6]),(0,[z0,z1,z2,z3,z528,z4,z6]),(0,[z106,z0,z1,z113,z3,z4,z6]),(0,[z529,z0,z1,z2,z3,z4,z6]),(0,[z530,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z531,z6])]],
   [[(0,[z0,z2,z3,z109,z4,z6,z85]),(0,[z0,z12,z1,z2,z532,z3,z6])],[(0,[z230,z0,z1,z2,z3,z4,z6]),(0,[z533,z0,z1,z2,z3,z4,z6]),(0,[z67,z0,z1,z113,z2,z3,z6]),(0,[z0,z1,z206,z2,z3,z4,z6]),(0,[z0,z12,z1,z2,z117,z3,z6]),(0,[z0,z12,z1,z2,z3,z6,z85]),(1,[z0,z2,z3,z31,z4,z6]),(0,[z0,z534,z1,z2,z3,z4,z6])],[(0,[z340,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z535]),(0,[z536,z0,z1,z2,z3,z4,z6]),(0,[z0,z72,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z537,z4,z6]),(0,[z0,z538,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z539,z3,z4,z6]),(0,[z0,z1,z2,z3,z3,z4,z6]),(0,[z0,z25,z1,z2,z4,z70,z6]),(0,[z0,z25,z1,z2,z4,z6,z112]),(0,[z0,z1,z2,z3,z4,z324,z6])],[(0,[z540,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z541]),(0,[z8,z0,z1,z2,z3,z6,z116]),(0,[z0,z12,z12,z1,z2,z3,z6]),(0,[z0,z1,z2,z532,z3,z4,z6]),(0,[z0,z1,z113,z2,z3,z4,z6]),(0,[z106,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z542,z4,z6])],[(0,[z543,z0,z1,z2,z3,z4,z6]),(0,[z0,z220,z1,z2,z3,z4,z6])],[(1,[z0,z286,z1,z2,z3,z6]),(0,[z213,z0,z1,z79,z3,z4,z6]),(0,[z30,z0,z1,z79,z3,z4,z6]),(0,[z55,z0,z1,z2,z35,z4,z6]),(0,[z0,z1,z2,z3,z544,z4,z6]),(0,[z55,z0,z1,z2,z4,z6,z46]),(0,[z0,z200,z1,z2,z3,z77,z4]),(0,[z545,z0,z1,z2,z3,z4,z6])],[(0,[z8,z56,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z526,z3,z4,z6]),(0,[z546,z0,z1,z2,z3,z4,z6]),(0,[z0,z25,z1,z177,z2,z4,z6]),(0,[z0,z1,z2,z547,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z3,z548,z4,z6]),(0,[z0,z549,z1,z2,z3,z4,z6]),(0,[z8,z0,z68,z1,z2,z3,z6]),(0,[z0,z1,z550,z2,z3,z4,z6]),(0,[z0,z12,z1,z2,z3,z114,z6]),(0,[z0,z1,z2,z3,z238,z4,z6]),(0,[z0,z1,z2,z483,z4,z6,z41]),(0,[z0,z1,z2,z44,z3,z4,z6])],[(0,[z0,z1,z313,z2,z3,z4,z6])],[(1,[z0,z1,z2,z526,z4,z6]),(0,[z24,z0,z1,z177,z3,z4,z6]),(0,[z0,z1,z177,z2,z10,z4,z6]),(0,[z55,z137,z0,z1,z2,z4,z6]),(0,[z8,z0,z1,z2,z146,z3,z6]),(0,[z551,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z552,z3,z4,z6]),(0,[z0,z1,z553,z2,z3,z4,z6])],[(0,[z0,z200,z25,z1,z2,z4,z6]),(0,[z0,z25,z1,z2,z117,z4,z6]),(0,[z0,z1,z410,z2,z3,z4,z6]),(0,[z14,z0,z12,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z356,z4,z6]),(1,[z0,z1,z2,z3,z119,z6])],[(0,[z34,z0,z1,z2,z3,z4,z6]),(0,[z1,z2,z63,z3,z35,z4,z6]),(0,[z55,z0,z1,z2,z203,z4,z6]),(0,[z0,z554,z1,z2,z3,z4,z6]),(0,[z555,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z556,z3,z4,z6])],[(0,[z55,z0,z1,z2,z79,z4,z6]),(0,[z0,z1,z2,z214,z79,z3,z4]),(0,[z557,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z558]),(0,[z559,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z560,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z561,z6])],[(0,[z0,z1,z2,z3,z562,z4,z6]),(0,[z0,z1,z2,z563,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z564]),(0,[z521,z55,z0,z1,z2,z4,z6]),(0,[z8,z0,z1,z2,z3,z88,z6]),(0,[z565,z0,z1,z2,z3,z4,z6])],[(0,[z566,z0,z1,z2,z3,z4,z6]),(0,[z8,z67,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z6,z6]),(0,[z0,z1,z2,z47,z3,z4,z6]),(0,[z55,z0,z299,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z567,z4,z6])]],
   [[(0,[z398,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z568,z6]),(0,[z0,z1,z2,z3,z569,z4,z6]),(0,[z570,z0,z1,z2,z3,z4,z6]),(0,[z571,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z572,z4,z6])],[(0,[z8,z0,z1,z26,z2,z3,z6]),(0,[z0,z1,z2,z3,z573,z4,z6]),(0,[z0,z1,z574,z2,z3,z4,z6]),(0,[z55,z0,z1,z40,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z85]),(0,[z0,z1,z2,z162,z3,z4,z6]),(1,[z0,z1,z2,z4,z6,z344]),(0,[z0,z575,z1,z2,z3,z4,z6]),(0,[z576,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z577,z3,z4,z6])],[(0,[z0,z1,z103,z2,z3,z4,z6]),(0,[z0,z1,z2,z37,z3,z4,z6]),(0,[z0,z25,z1,z2,z15,z4,z6]),(0,[z55,z0,z1,z2,z158,z4,z6]),(0,[z0,z1,z578,z2,z3,z4,z6]),(0,[z241,z0,z12,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z579,z4,z6]),(0,[z0,z1,z2,z228,z3,z4,z6]),(0,[z0,z1,z2,z3,z580,z4,z6])],[(0,[z104,z1,z2,z3,z35,z4,z6]),(0,[z0,z1,z2,z3,z581,z4,z6]),(0,[z42,z0,z1,z2,z3,z4,z23]),(0,[z8,z0,z1,z2,z3,z59,z6]),(0,[z0,z1,z2,z3,z582,z4,z6])],[(0,[z55,z0,z69,z1,z2,z4,z6]),(0,[z213,z0,z1,z2,z3,z4,z6]),(0,[z30,z0,z1,z2,z3,z4,z6]),(0,[z583,z0,z1,z2,z3,z4,z6]),(0,[z584,z0,z1,z2,z3,z4,z6]),(0,[z585,z0,z1,z2,z3,z4,z6])],[(0,[z148,z0,z12,z1,z2,z3,z6]),(0,[z0,z25,z1,z2,z4,z6,z23]),(0,[z0,z1,z2,z586,z3,z4,z6]),(0,[z0,z1,z2,z258,z3,z4,z6]),(0,[z0,z1,z587,z2,z3,z4,z6])],[(0,[z588,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z589,z3,z4,z6]),(0,[z8,z0,z2,z117,z3,z4,z6]),(0,[z0,z590,z1,z2,z3,z4,z6])],[(0,[z591,z0,z1,z2,z3,z4,z6]),(0,[z592,z0,z1,z2,z3,z4,z6]),(0,[z0,z17,z1,z2,z63,z4,z6]),(0,[z0,z1,z2,z3,z593,z4,z6]),(0,[z0,z1,z2,z228,z3,z6,z46])]],
   [[(0,[z0,z594,z1,z2,z3,z4,z6]),(0,[z595,z0,z1,z2,z3,z4,z6]),(0,[z24,z0,z1,z3,z88,z4,z6]),(0,[z55,z0,z25,z1,z2,z4,z6]),(0,[z0,z1,z40,z146,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z114,z6]),(0,[z0,z1,z2,z596,z3,z4,z6]),(0,[z90,z0,z1,z2,z3,z4,z43])],[(0,[z8,z0,z1,z2,z3,z35,z6]),(0,[z0,z1,z2,z3,z4,z6,z597]),(0,[z0,z25,z1,z2,z4,z6,z41]),(0,[z0,z1,z2,z3,z4,z6,z598]),(0,[z14,z0,z1,z2,z4,z6,z46]),(0,[z0,z1,z40,z2,z3,z4,z6])],[(0,[z148,z24,z0,z2,z3,z4,z6]),(0,[z381,z0,z1,z2,z79,z4,z6]),(0,[z599,z0,z1,z2,z3,z4,z6]),(0,[z600,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z44,z158,z3,z6])],[(0,[z148,z8,z0,z1,z2,z3,z6]),(0,[z56,z0,z12,z1,z2,z3,z6]),(0,[z55,z0,z1,z2,z4,z75,z6]),(0,[z55,z0,z1,z2,z93,z4,z6]),(0,[z0,z426,z1,z2,z3,z4,z6]),(0,[z8,z0,z1,z2,z3,z109,z6])],[(0,[z104,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z601])],[(0,[z0,z1,z2,z3,z4,z240,z6]),(0,[z8,z0,z1,z2,z110,z3,z6]),(0,[z0,z200,z1,z2,z3,z4,z112]),(0,[z0,z140,z1,z2,z3,z4,z6])],[(0,[z602,z0,z1,z2,z3,z4,z6]),(0,[z24,z56,z0,z2,z3,z4,z6]),(0,[z391,z0,z1,z2,z37,z3,z4]),(0,[z0,z1,z2,z3,z59,z4,z6])],[(0,[z603,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z162,z4,z6,z85]),(0,[z0,z12,z1,z2,z3,z6,z116]),(0,[z137,z0,z1,z2,z3,z4,z41]),(0,[z0,z1,z2,z3,z604,z4,z6]),(0,[z605,z0,z1,z2,z3,z4,z6])]],
   [[(1,[z381,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z130,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z606]),(0,[z137,z0,z1,z2,z158,z3,z4])],[(0,[z55,z0,z1,z2,z9,z4,z6]),(0,[z0,z25,z1,z2,z228,z4,z6])],[(0,[z607,z0,z1,z2,z3,z4,z6]),(0,[z0,z25,z1,z103,z2,z4,z6]),(0,[z67,z0,z1,z2,z608,z4,z6]),(0,[z0,z1,z2,z609,z3,z4,z6]),(0,[z570,z55,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z610,z4,z6]),(0,[z611,z0,z1,z2,z3,z4,z6])],[(0,[z612,z0,z1,z2,z3,z4,z6]),(0,[z0,z12,z68,z1,z2,z3,z6]),(0,[z55,z0,z1,z113,z2,z4,z6]),(0,[z613,z0,z1,z2,z3,z4,z6]),(0,[z8,z90,z0,z1,z2,z3,z6]),(0,[z282,z0,z12,z1,z2,z3,z6]),(1,[z0,z1,z2,z4,z6,z284]),(0,[z0,z1,z2,z3,z4,z614,z6])],[(0,[z0,z81,z1,z2,z3,z4,z6]),(0,[z213,z30,z1,z2,z3,z4,z6]),(1,[z55,z0,z25,z2,z4,z6]),(0,[z0,z12,z25,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z615,z4,z6]),(0,[z616,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z617,z4,z6])],[(0,[z0,z1,z2,z411,z79,z4,z6]),(0,[z618,z0,z1,z2,z3,z4,z6]),(0,[z55,z0,z2,z117,z3,z4,z6]),(0,[z0,z1,z2,z619,z3,z4,z6]),(0,[z0,z12,z1,z2,z146,z3,z6]),(0,[z14,z0,z1,z2,z158,z4,z6]),(0,[z0,z1,z2,z4,z6,z43,z46]),(0,[z620,z0,z1,z2,z3,z4,z6])],[(1,[z32,z0,z1,z3,z4,z6]),(0,[z0,z1,z2,z621,z3,z4,z6]),(0,[z118,z0,z1,z2,z3,z4,z6]),(1,[z0,z25,z2,z59,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z622])],[(0,[z74,z106,z0,z1,z2,z3,z6]),(0,[z0,z25,z1,z550,z2,z4,z6]),(0,[z0,z25,z1,z2,z4,z6,z304]),(0,[z0,z12,z1,z2,z3,z156,z6]),(0,[z0,z1,z2,z51,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z623,z3,z4,z6]),(0,[z0,z1,z2,z624,z3,z4,z6]),(1,[z0,z428,z2,z3,z4,z6]),(0,[z0,z1,z2,z625,z3,z4,z6])],[(0,[z8,z0,z1,z2,z3,z6,z85]),(0,[z626,z0,z1,z2,z3,z4,z6])],[(1,[z104,z1,z2,z35,z4,z6]),(0,[z0,z1,z13,z3,z4,z114,z6]),(0,[z0,z1,z2,z158,z3,z4,z43])],[(0,[z14,z0,z25,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z344]),(0,[z0,z1,z2,z3,z4,z627,z6]),(0,[z76,z0,z1,z2,z18,z3,z6]),(0,[z0,z1,z560,z3,z4,z6,z43]),(0,[z0,z1,z424,z2,z3,z4,z6])],[(0,[z0,z1,z2,z3,z628,z4,z6]),(0,[z8,z0,z12,z1,z2,z3,z6]),(0,[z0,z1,z2,z136,z3,z4,z6]),(0,[z0,z1,z142,z2,z3,z4,z6]),(0,[z0,z1,z2,z263,z4,z6,z41])],[(0,[z629,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z630,z2,z3,z4,z6]),(1,[z0,z1,z2,z608,z4,z6]),(0,[z0,z219,z25,z1,z2,z4,z6]),(0,[z0,z239,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z458,z4,z6]),(0,[z0,z200,z2,z3,z4,z6,z112]),(0,[z14,z0,z1,z3,z88,z4,z6])],[(0,[z0,z27,z1,z26,z2,z3,z6]),(0,[z1,z2,z3,z4,z70,z6,z23]),(0,[z631,z0,z1,z2,z3,z4,z6]),(0,[z8,z0,z1,z2,z619,z3,z6]),(0,[z0,z12,z1,z2,z18,z3,z6]),(0,[z0,z17,z1,z2,z4,z6,z43]),(0,[z0,z1,z2,z632,z3,z4,z6]),(0,[z0,z633,z1,z2,z3,z4,z6])],[(0,[z148,z0,z26,z2,z3,z4,z6]),(1,[z0,z2,z245,z3,z4,z6]),(0,[z634,z0,z1,z2,z3,z4,z6]),(0,[z0,z68,z25,z1,z2,z4,z6]),(0,[z0,z25,z1,z2,z146,z4,z6]),(0,[z0,z1,z427,z2,z3,z4,z6]),(0,[z0,z1,z2,z635,z3,z4,z6])]],
   [[(0,[z0,z12,z1,z2,z3,z9,z6]),(0,[z0,z1,z2,z3,z636,z4,z6]),(0,[z0,z1,z2,z167,z3,z4,z6]),(1,[z8,z0,z1,z2,z3,z6]),(0,[z8,z0,z1,z2,z3,z114,z6]),(0,[z0,z1,z2,z3,z637,z4,z6]),(0,[z0,z1,z2,z13,z3,z4,z247]),(0,[z0,z1,z2,z483,z3,z4,z6])],[(0,[z0,z68,z1,z3,z88,z4,z6]),(0,[z416,z0,z25,z1,z2,z4,z6]),(0,[z8,z0,z1,z2,z3,z6,z598]),(0,[z0,z1,z141,z2,z15,z4,z6]),(0,[z0,z1,z2,z3,z638,z4,z6])],[(0,[z0,z1,z639,z2,z3,z4,z6]),(0,[z0,z1,z36,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z640,z4,z6]),(0,[z0,z1,z2,z3,z641,z4,z6]),(0,[z55,z0,z200,z1,z2,z4,z6]),(0,[z8,z8,z0,z1,z2,z3,z6]),(0,[z0,z1,z642,z2,z3,z4,z6])],[(0,[z0,z1,z2,z643,z3,z4,z6]),(0,[z0,z644,z1,z2,z3,z4,z6]),(0,[z0,z200,z1,z40,z2,z3,z4]),(0,[z645,z0,z1,z2,z3,z4,z6]),(1,[z106,z0,z1,z13,z3,z6]),(0,[z0,z2,z3,z31,z4,z6,z46])],[(0,[z398,z0,z1,z26,z2,z3,z4]),(0,[z0,z25,z1,z2,z88,z4,z6]),(0,[z646,z0,z1,z2,z3,z4,z6]),(0,[z0,z12,z1,z2,z3,z6,z43]),(0,[z0,z1,z2,z647,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z648])],[(0,[z148,z0,z25,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z649,z4,z6]),(0,[z0,z1,z2,z3,z650,z4,z6])],[(0,[z0,z25,z1,z26,z2,z4,z6]),(0,[z55,z0,z1,z2,z4,z70,z6]),(0,[z651,z0,z1,z2,z3,z4,z6]),(1,[z0,z25,z2,z109,z4,z6]),(0,[z55,z0,z1,z2,z4,z6,z112]),(0,[z8,z0,z12,z2,z3,z4,z6]),(0,[z0,z652,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z158,z4,z6,z43]),(1,[z0,z1,z424,z2,z4,z6])],[(0,[z0,z286,z1,z2,z3,z4,z6]),(0,[z653,z0,z1,z2,z3,z4,z6]),(0,[z0,z654,z1,z2,z3,z4,z6]),(0,[z74,z67,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z156,z6]),(0,[z0,z1,z560,z2,z3,z4,z6]),(0,[z655,z0,z1,z2,z3,z4,z6])]],
   [[(0,[z0,z656,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z657,z4,z6]),(0,[z42,z0,z200,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z4,z658,z6]),(0,[z24,z0,z12,z1,z2,z3,z6]),(0,[z166,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z40,z2,z3,z4,z116])],[(0,[z0,z1,z2,z3,z4,z6,z659]),(0,[z0,z1,z2,z3,z660,z4,z6]),(0,[z0,z1,z2,z3,z4,z661,z6]),(0,[z0,z1,z111,z2,z3,z4,z6]),(0,[z0,z1,z40,z2,z3,z88,z4])],[(0,[z69,z1,z26,z2,z3,z4,z6]),(0,[z56,z0,z25,z1,z2,z4,z6]),(0,[z0,z662,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z663,z4,z6])],[(0,[z0,z17,z1,z2,z35,z4,z6]),(0,[z1,z2,z3,z4,z253,z6,z112]),(0,[z252,z0,z1,z2,z3,z4,z156]),(0,[z664,z0,z1,z2,z3,z4,z6])],[(0,[z338,z8,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z367,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z284]),(0,[z0,z1,z665,z2,z3,z4,z6])],[(0,[z55,z0,z1,z2,z117,z4,z6]),(0,[z375,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z503,z6,z112]),(0,[z0,z1,z2,z666,z3,z4,z6]),(0,[z0,z428,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z667,z3,z4,z6])],[(0,[z668,z0,z1,z2,z3,z4,z6]),(0,[z67,z0,z25,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z669,z4,z6]),(0,[z0,z670,z1,z2,z3,z4,z6]),(0,[z24,z8,z0,z1,z2,z3,z6]),(0,[z0,z274,z25,z1,z2,z4,z6]),(0,[z0,z1,z3,z473,z4,z6,z112]),(0,[z137,z0,z140,z1,z2,z3,z4])]],
   [[(0,[z671,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z411,z4,z6]),(0,[z0,z672,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z673,z6]),(0,[z137,z0,z200,z1,z2,z3,z4])],[(0,[z0,z1,z2,z3,z674,z4,z6]),(0,[z213,z0,z1,z103,z3,z4,z6]),(0,[z30,z0,z1,z103,z3,z4,z6]),(0,[z453,z0,z25,z1,z2,z4,z6]),(0,[z0,z25,z1,z2,z3,z4,z6]),(0,[z55,z14,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z79,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z675]),(0,[z0,z1,z361,z2,z3,z4,z6]),(0,[z0,z12,z1,z2,z3,z6,z46])],[(0,[z676,z0,z1,z2,z3,z4,z6]),(1,[z55,z0,z2,z117,z4,z6]),(0,[z0,z72,z12,z1,z2,z3,z6])],[(0,[z0,z1,z2,z677,z3,z4,z6]),(0,[z76,z0,z12,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z6,z678]),(0,[z0,z1,z2,z3,z4,z6,z43]),(0,[z0,z1,z2,z3,z93,z4,z116])],[(0,[z0,z1,z2,z245,z3,z4,z6]),(0,[z0,z1,z2,z679,z3,z4,z6]),(0,[z680,z0,z1,z2,z3,z4,z6]),(0,[z55,z0,z1,z2,z15,z4,z6]),(0,[z0,z1,z2,z13,z3,z4,z6])],[(1,[z0,z1,z2,z58,z4,z6]),(0,[z681,z0,z1,z2,z3,z4,z6]),(0,[z682,z0,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z3,z4,z324])],[(0,[z0,z1,z2,z3,z608,z4,z6]),(0,[z0,z1,z2,z195,z3,z4,z6]),(0,[z0,z683,z1,z2,z3,z4,z6]),(1,[z90,z0,z1,z2,z15,z4])]],
   [[(0,[z148,z1,z103,z2,z3,z4,z6]),(0,[z56,z0,z1,z2,z3,z270,z6]),(0,[z55,z0,z1,z2,z4,z6,z23]),(0,[z55,z89,z0,z1,z2,z4,z6]),(1,[z55,z0,z12,z1,z2,z6]),(0,[z55,z0,z17,z1,z2,z4,z6]),(0,[z60,z0,z1,z2,z3,z4,z6]),(0,[z684,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z685,z6]),(1,[z0,z1,z2,z228,z6,z46]),(1,[z0,z1,z3,z169,z4,z6])],[(0,[z0,z1,z2,z63,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z253,z6]),(0,[z0,z686,z1,z2,z3,z4,z6]),(1,[z0,z1,z2,z263,z4,z6])],[(1,[z0,z25,z1,z2,z4,z6])],[(0,[z67,z0,z1,z2,z3,z9,z6]),(0,[z42,z0,z1,z2,z3,z4,z6]),(0,[z687,z0,z1,z2,z3,z4,z6]),(0,[z372,z8,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z77,z4,z6]),(0,[z0,z1,z2,z688,z3,z4,z6]),(0,[z689,z0,z1,z2,z3,z4,z6])],[(0,[z690,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z691]),(0,[z692,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z693,z4,z6]),(0,[z8,z0,z25,z1,z2,z4,z6]),(0,[z55,z0,z1,z2,z4,z6,z41]),(0,[z0,z1,z2,z117,z3,z123,z6]),(0,[z83,z8,z0,z1,z2,z3,z6]),(1,[z0,z1,z111,z3,z4,z6]),(0,[z0,z1,z2,z3,z503,z4,z6])],[(0,[z0,z1,z2,z3,z4,z6,z694]),(0,[z0,z68,z1,z37,z3,z4,z6])],[(0,[z0,z1,z2,z3,z413,z4,z6]),(0,[z0,z695,z1,z2,z3,z4,z6])],[(0,[z0,z1,z120,z26,z2,z3,z4]),(0,[z0,z25,z1,z2,z4,z6,z85]),(0,[z8,z0,z1,z2,z3,z156,z6]),(0,[z0,z1,z2,z146,z3,z4,z6]),(0,[z0,z1,z696,z2,z3,z4,z6])]],
   [[(0,[z0,z1,z2,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z697,z6]),(0,[z354,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z473,z4,z6])],[(1,[z340,z0,z1,z2,z4,z6]),(0,[z0,z1,z698,z2,z3,z4,z6]),(0,[z334,z0,z1,z2,z3,z4,z6]),(0,[z131,z0,z12,z1,z2,z3,z6]),(0,[z0,z699,z1,z2,z3,z4,z6])],[(0,[z56,z0,z1,z2,z62,z4,z6]),(0,[z56,z0,z177,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z35,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z46])],[(0,[z0,z1,z2,z258,z117,z3,z6])],[(0,[z0,z1,z700,z2,z3,z4,z6]),(0,[z55,z0,z1,z2,z228,z4,z6]),(0,[z701,z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z702,z4,z6]),(0,[z703,z0,z1,z2,z3,z4,z6])],[(0,[z55,z0,z1,z103,z2,z4,z6]),(0,[z0,z177,z2,z37,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z6,z251]),(0,[z0,z1,z2,z704,z3,z4,z6])],[(0,[z8,z0,z1,z2,z18,z3,z6])],[(0,[z0,z1,z2,z3,z4,z6,z705]),(0,[z8,z104,z0,z1,z2,z3,z6]),(0,[z680,z55,z0,z1,z2,z4,z6]),(0,[z131,z8,z0,z1,z2,z3,z6]),(0,[z0,z124,z1,z2,z109,z4,z6]),(0,[z0,z1,z2,z433,z3,z4,z6]),(0,[z0,z706,z1,z2,z3,z4,z6])]]]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
def bkB : List (List (List (ℕ × List W))) :=
  [[[(0,[z0,z707,z1,z2,z3,z6]),(0,[z106,z0,z1,z708,z3,z6])],[(0,[z0,z1,z3,z709,z4,z6]),(0,[z97,z0,z1,z2,z18,z6])],[(0,[z0,z25,z2,z635,z4,z6]),(0,[z0,z321,z1,z2,z433,z6]),(0,[z0,z1,z2,z710,z4,z6])],[(0,[z680,z0,z1,z2,z4,z171])],[(0,[z388,z0,z2,z264,z3,z6]),(0,[z0,z25,z2,z458,z4,z6]),(0,[z0,z25,z1,z2,z4,z247])],[(0,[z148,z27,z26,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z711]),(0,[z0,z1,z2,z712,z4,z6]),(0,[z453,z8,z0,z25,z2,z6]),(0,[z60,z0,z2,z3,z77,z119]),(0,[z14,z0,z1,z4,z156,z6])],[(0,[z0,z1,z2,z713,z4,z6]),(0,[z0,z1,z2,z3,z714,z6]),(0,[z0,z1,z2,z6,z205,z43]),(0,[z0,z715,z1,z2,z4,z6])],[],[(0,[z213,z1,z264,z79,z3,z6]),(0,[z76,z0,z1,z2,z3,z348]),(0,[z0,z301,z1,z40,z3,z4])],[(0,[z398,z0,z12,z1,z2,z3]),(0,[z0,z2,z411,z245,z4,z6]),(0,[z55,z0,z327,z1,z2,z6])],[(0,[z1,z2,z3,z4,z70,z659]),(0,[z716,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z717]),(0,[z55,z8,z0,z2,z117,z6]),(0,[z0,z1,z3,z4,z718,z6]),(0,[z719,z0,z1,z2,z4,z6])],[(0,[z8,z0,z25,z2,z413,z6]),(0,[z0,z25,z202,z2,z4,z6]),(0,[z0,z25,z2,z632,z4,z6])],[(0,[z55,z0,z2,z245,z4,z6]),(0,[z166,z319,z1,z2,z3,z6]),(0,[z137,z0,z12,z1,z3,z88]),(0,[z137,z0,z1,z3,z638,z4]),(0,[z0,z1,z2,z4,z6,z187]),(0,[z0,z1,z720,z2,z3,z6])],[(0,[z24,z0,z54,z3,z4,z6])],[],[(0,[z0,z286,z1,z260,z3,z6]),(0,[z0,z721,z1,z2,z3,z6]),(0,[z0,z321,z1,z2,z136,z6])]],
   [[(0,[z385,z0,z25,z2,z4,z6]),(0,[z8,z229,z0,z25,z2,z6]),(0,[z0,z321,z25,z1,z2,z6]),(0,[z8,z0,z1,z2,z722,z6])],[(0,[z22,z1,z2,z3,z4,z705])],[(0,[z0,z1,z2,z3,z723,z6]),(0,[z0,z1,z724,z2,z4,z6]),(0,[z0,z12,z665,z2,z3,z6]),(1,[z0,z1,z560,z158,z4])],[(0,[z354,z1,z111,z3,z4,z6])],[(0,[z0,z1,z2,z3,z725,z6]),(0,[z0,z1,z2,z726,z4,z6]),(0,[z0,z2,z727,z3,z4,z6]),(0,[z8,z0,z370,z2,z3,z6])],[(0,[z55,z252,z0,z1,z2,z4]),(0,[z8,z0,z2,z3,z593,z6])],[(0,[z728,z0,z1,z3,z4,z6]),(0,[z14,z0,z1,z273,z4,z6]),(0,[z729,z1,z2,z3,z4,z6])],[(0,[z730,z0,z1,z2,z3,z6]),(0,[z55,z0,z12,z1,z2,z6]),(0,[z338,z0,z1,z2,z110,z6])],[(0,[z0,z731,z2,z3,z4,z6]),(0,[z55,z391,z0,z1,z2,z4]),(0,[z0,z1,z2,z3,z732,z6]),(0,[z0,z2,z733,z59,z4,z6]),(0,[z8,z0,z25,z2,z156,z6]),(0,[z0,z1,z734,z2,z3,z6])],[(0,[z0,z25,z1,z2,z4,z6]),(0,[z0,z1,z2,z735,z3,z6]),(0,[z338,z8,z0,z25,z2,z6]),(0,[z1,z2,z3,z4,z736,z6])],[(0,[z213,z654,z1,z3,z4,z6]),(0,[z0,z1,z2,z737,z4,z6]),(0,[z0,z1,z2,z15,z4,z622]),(0,[z0,z1,z2,z738,z3,z4])],[(0,[z0,z739,z2,z3,z4,z6]),(0,[z524,z0,z1,z40,z3,z4]),(0,[z8,z0,z2,z162,z6,z85]),(0,[z0,z1,z2,z740,z3,z4])],[(0,[z0,z1,z2,z741,z4,z6]),(0,[z22,z1,z2,z3,z4,z742]),(0,[z166,z391,z1,z2,z3,z4]),(0,[z131,z8,z0,z25,z2,z6])],[(0,[z1,z743,z79,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z744]),(0,[z213,z381,z1,z79,z4,z6]),(0,[z24,z0,z25,z37,z4,z6]),(0,[z0,z1,z2,z4,z6,z745])],[(0,[z0,z746,z1,z2,z4,z6]),(0,[z0,z1,z747,z2,z4,z6]),(0,[z1,z2,z3,z503,z253,z6])]],
   [[(0,[z0,z1,z113,z277,z3,z6]),(0,[z1,z3,z473,z4,z253,z6]),(0,[z0,z748,z1,z2,z3,z6])],[(0,[z388,z213,z1,z3,z4,z6]),(0,[z8,z0,z25,z2,z9,z6]),(0,[z0,z1,z2,z749,z3,z6])],[(0,[z0,z1,z2,z258,z3,z6]),(0,[z8,z0,z2,z3,z650,z6])],[(0,[z0,z750,z1,z2,z4,z6]),(0,[z0,z1,z2,z3,z751,z6])],[(0,[z0,z1,z2,z3,z752,z6]),(1,[z0,z25,z2,z47,z6]),(0,[z8,z0,z1,z2,z3,z753]),(0,[z0,z17,z1,z2,z217,z6])],[(0,[z8,z0,z25,z2,z6,z43]),(0,[z0,z1,z754,z2,z4,z6]),(0,[z0,z1,z2,z755,z3,z6])],[(0,[z0,z1,z2,z3,z270,z6]),(0,[z756,z0,z1,z2,z4,z6])],[(0,[z0,z1,z2,z264,z3,z6]),(0,[z0,z1,z2,z3,z757,z6]),(0,[z0,z1,z2,z758,z3,z6]),(0,[z0,z1,z141,z2,z6,z205]),(0,[z0,z1,z2,z759,z4,z6])],[(0,[z32,z56,z0,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z760]),(0,[z0,z1,z2,z3,z761,z6]),(0,[z0,z1,z762,z2,z4,z6])],[(0,[z148,z1,z120,z2,z3,z4]),(0,[z0,z27,z1,z120,z2,z3]),(0,[z0,z2,z3,z4,z6,z763]),(0,[z0,z1,z2,z764,z4,z6])],[(0,[z55,z398,z0,z1,z2,z4]),(0,[z0,z1,z141,z389,z4,z6]),(0,[z0,z310,z25,z2,z4,z6])],[(0,[z0,z1,z2,z765,z4,z6]),(0,[z0,z766,z1,z2,z4,z6]),(0,[z0,z1,z2,z44,z3,z6]),(0,[z0,z1,z560,z4,z6,z46])],[(0,[z8,z42,z0,z25,z2,z6]),(0,[z0,z1,z2,z3,z767,z6])],[(0,[z0,z1,z2,z768,z4,z6]),(0,[z0,z25,z1,z2,z294,z6]),(0,[z55,z0,z2,z733,z4,z6])],[(0,[z8,z0,z219,z25,z2,z6]),(0,[z0,z2,z3,z769,z4,z112]),(0,[z90,z0,z1,z2,z6,z205])],[(0,[z398,z0,z1,z380,z2,z4]),(0,[z14,z0,z1,z405,z4,z6]),(0,[z163,z0,z25,z2,z4,z6]),(0,[z770,z0,z1,z2,z4,z6]),(0,[z8,z137,z0,z1,z3,z88]),(0,[z0,z771,z1,z2,z3,z6])]],
   [[(0,[z0,z1,z2,z62,z4,z6]),(0,[z0,z772,z2,z3,z4,z6])],[(0,[z381,z0,z2,z245,z4,z6]),(0,[z773,z0,z1,z2,z4,z6]),(0,[z0,z1,z111,z433,z4,z6])],[(0,[z148,z24,z213,z3,z4,z6]),(0,[z97,z0,z25,z2,z4,z6]),(0,[z0,z1,z146,z542,z4,z6])],[(0,[z0,z12,z1,z260,z3,z6]),(0,[z0,z1,z2,z3,z774,z6]),(0,[z0,z1,z775,z2,z4,z6]),(0,[z8,z0,z514,z2,z3,z6]),(0,[z8,z0,z274,z25,z2,z6]),(0,[z8,z0,z25,z40,z2,z6]),(0,[z8,z0,z25,z2,z6,z46])],[(0,[z0,z25,z1,z2,z258,z6]),(0,[z354,z12,z1,z2,z3,z6]),(0,[z0,z200,z2,z136,z4,z112]),(0,[z0,z1,z4,z718,z156,z6]),(0,[z0,z776,z1,z2,z4,z6])],[(0,[z56,z69,z2,z3,z4,z6]),(0,[z0,z1,z40,z3,z4,z292])],[(0,[z0,z777,z2,z3,z4,z6]),(1,[z8,z0,z2,z162,z6]),(0,[z778,z0,z1,z2,z4,z6])],[(0,[z0,z319,z1,z2,z3,z6]),(0,[z0,z1,z2,z779,z4,z6]),(0,[z780,z0,z1,z2,z4,z6])],[],[(0,[z8,z0,z1,z260,z3,z6]),(0,[z137,z0,z1,z496,z3,z4]),(0,[z0,z319,z1,z402,z2,z6]),(0,[z0,z1,z2,z781,z4,z6]),(0,[z8,z0,z2,z91,z3,z6]),(0,[z8,z0,z2,z11,z6,z85]),(0,[z0,z12,z1,z782,z2,z6])],[(0,[z0,z1,z2,z722,z4,z6]),(0,[z388,z30,z0,z3,z4,z6]),(0,[z0,z2,z783,z3,z4,z6]),(0,[z784,z0,z1,z2,z3,z6]),(0,[z0,z2,z3,z785,z4,z6])],[(0,[z0,z1,z2,z108,z3,z4])],[(0,[z213,z25,z1,z79,z4,z6]),(0,[z381,z0,z12,z1,z2,z6]),(0,[z0,z1,z786,z2,z3,z6]),(0,[z166,z1,z36,z2,z4,z6]),(0,[z14,z0,z12,z1,z156,z6]),(0,[z0,z1,z787,z3,z4,z6])],[(0,[z340,z0,z27,z1,z2,z6]),(0,[z0,z1,z2,z788,z4,z6]),(0,[z0,z25,z2,z84,z4,z6]),(0,[z90,z0,z1,z2,z432,z4])],[(0,[z69,z2,z194,z3,z4,z6]),(0,[z0,z789,z1,z2,z3,z6]),(0,[z0,z25,z1,z111,z4,z6])],[(0,[z340,z0,z1,z120,z2,z4]),(0,[z0,z25,z428,z2,z4,z6]),(0,[z0,z1,z2,z790,z4,z6])]],
   [[(0,[z0,z2,z3,z109,z123,z6]),(0,[z0,z1,z13,z708,z3,z6])],[(0,[z0,z12,z1,z2,z58,z6])],[(0,[z0,z1,z2,z136,z4,z6]),(1,[z0,z1,z4,z718,z6])],[(0,[z0,z1,z791,z3,z4,z6]),(0,[z0,z1,z2,z792,z4,z6]),(0,[z0,z1,z2,z532,z6,z46]),(0,[z0,z793,z2,z3,z4,z6]),(1,[z0,z1,z40,z483,z4])],[(0,[z0,z1,z2,z62,z294,z6]),(0,[z0,z794,z1,z2,z3,z6]),(0,[z0,z1,z40,z3,z4,z335])],[(0,[z0,z1,z36,z2,z130,z6]),(0,[z249,z0,z1,z410,z3,z6]),(0,[z0,z1,z2,z4,z795,z6])],[(0,[z0,z1,z113,z708,z3,z6])],[(0,[z0,z1,z2,z3,z4,z796]),(0,[z8,z0,z1,z2,z58,z6]),(0,[z0,z1,z2,z195,z10,z6]),(0,[z8,z0,z2,z117,z3,z6]),(0,[z0,z25,z1,z560,z4,z6]),(0,[z0,z1,z40,z263,z4,z41])],[(0,[z0,z1,z483,z88,z4,z6])],[(0,[z56,z69,z2,z3,z294,z6]),(0,[z0,z1,z2,z797,z4,z6]),(0,[z0,z798,z1,z2,z4,z6]),(0,[z0,z1,z2,z162,z4,z6])],[(0,[z166,z1,z2,z3,z4,z6]),(0,[z34,z1,z2,z799,z4,z6]),(0,[z67,z426,z1,z2,z3,z6]),(0,[z0,z1,z206,z4,z156,z6]),(0,[z241,z0,z1,z2,z228,z6]),(0,[z0,z1,z2,z3,z6,z800]),(0,[z0,z1,z2,z801,z4,z6])],[(0,[z802,z1,z2,z3,z4,z6]),(0,[z0,z321,z1,z3,z473,z6])],[(0,[z32,z69,z1,z3,z4,z6]),(0,[z55,z32,z0,z1,z4,z6]),(0,[z8,z0,z25,z313,z2,z6])],[(0,[z104,z1,z550,z2,z4,z6]),(0,[z1,z111,z3,z4,z253,z6])],[(0,[z148,z122,z2,z3,z4,z6]),(0,[z0,z1,z803,z2,z3,z4]),(0,[z351,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z6,z804]),(0,[z22,z1,z2,z3,z4,z23]),(0,[z0,z25,z2,z47,z3,z6]),(0,[z0,z2,z117,z4,z6,z344]),(0,[z0,z1,z2,z136,z503,z6]),(0,[z0,z805,z1,z2,z3,z6])],[(0,[z69,z2,z3,z4,z697,z6]),(0,[z89,z1,z2,z35,z4,z6]),(0,[z1,z2,z3,z4,z806,z6])]],
   [[(0,[z83,z0,z1,z2,z6,z46])],[(0,[z0,z1,z2,z195,z3,z6]),(0,[z8,z0,z2,z162,z3,z6]),(0,[z0,z2,z3,z807,z4,z6])],[(0,[z388,z0,z2,z3,z4,z6]),(0,[z391,z0,z1,z2,z3,z4]),(0,[z55,z0,z355,z2,z4,z6]),(0,[z55,z8,z0,z2,z6,z85]),(0,[z808,z0,z12,z1,z2,z3]),(0,[z60,z0,z12,z2,z3,z77])],[(0,[z0,z1,z3,z809,z4,z6]),(0,[z388,z213,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z810]),(0,[z338,z0,z1,z2,z240,z6]),(0,[z0,z428,z2,z3,z6,z116])],[(0,[z148,z639,z2,z3,z4,z6]),(0,[z0,z811,z2,z3,z4,z6]),(0,[z391,z0,z1,z402,z2,z4]),(0,[z0,z1,z2,z3,z123,z6]),(0,[z0,z25,z1,z169,z4,z6]),(0,[z8,z0,z1,z2,z812,z6])],[(0,[z8,z0,z2,z3,z96,z6]),(0,[z0,z12,z1,z2,z238,z6])],[(0,[z8,z0,z197,z2,z3,z6]),(0,[z0,z220,z1,z361,z3,z6]),(0,[z0,z12,z1,z2,z3,z324]),(0,[z0,z1,z146,z4,z718,z6]),(0,[z0,z428,z2,z228,z6,z46])],[(0,[z0,z12,z443,z2,z3,z6]),(0,[z0,z1,z2,z4,z718,z6])],[(0,[z0,z1,z2,z3,z813,z6])],[(0,[z55,z0,z534,z2,z4,z6])],[(0,[z340,z0,z1,z260,z4,z6]),(0,[z354,z200,z1,z2,z3,z4])],[(0,[z372,z0,z1,z2,z3,z598]),(0,[z8,z0,z1,z2,z238,z6]),(0,[z106,z0,z1,z16,z13,z6])],[(0,[z8,z0,z1,z2,z3,z324]),(0,[z0,z1,z40,z353,z3,z4])],[(0,[z166,z1,z402,z2,z4,z6]),(0,[z8,z0,z207,z2,z3,z6])],[(0,[z0,z72,z1,z2,z413,z6]),(0,[z0,z1,z814,z2,z4,z6]),(0,[z106,z0,z1,z13,z238,z6]),(0,[z0,z815,z1,z2,z3,z6])],[(0,[z8,z0,z2,z3,z465,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z247])],[(0,[z816,z0,z1,z2,z3,z6]),(0,[z0,z2,z3,z817,z4,z6]),(0,[z0,z1,z2,z458,z6,z46]),(0,[z0,z1,z2,z3,z6,z818])],[(0,[z8,z305,z0,z25,z2,z6]),(0,[z0,z1,z2,z158,z4,z302]),(0,[z0,z1,z40,z483,z4,z6]),(0,[z819,z0,z1,z2,z4,z6])],[(0,[z1,z2,z3,z4,z253,z6]),(0,[z0,z1,z2,z3,z820,z6]),(0,[z0,z1,z821,z2,z4,z6]),(0,[z8,z22,z0,z25,z2,z6])],[(0,[z55,z0,z1,z822,z4,z6])],[(0,[z521,z0,z1,z2,z4,z283])],[(0,[z0,z823,z1,z2,z3,z6]),(0,[z0,z1,z2,z824,z3,z6]),(0,[z0,z1,z402,z2,z130,z6]),(0,[z55,z0,z12,z2,z109,z6]),(0,[z0,z1,z560,z158,z3,z4])],[(0,[z8,z213,z0,z25,z2,z6]),(0,[z391,z0,z1,z36,z2,z4]),(0,[z8,z0,z25,z410,z2,z6]),(0,[z0,z1,z2,z11,z4,z6]),(0,[z0,z200,z2,z3,z4,z112]),(0,[z0,z200,z3,z473,z4,z112])],[(0,[z0,z1,z2,z825,z4,z6]),(0,[z0,z25,z1,z2,z503,z6]),(0,[z8,z0,z180,z2,z3,z6]),(0,[z14,z0,z428,z2,z4,z6])],[(0,[z56,z25,z69,z2,z4,z6]),(0,[z388,z381,z0,z2,z4,z6]),(0,[z8,z0,z25,z2,z18,z6]),(0,[z0,z1,z2,z826,z3,z6])],[(0,[z0,z25,z1,z40,z4,z41])],[(0,[z8,z30,z0,z25,z2,z6]),(0,[z55,z76,z0,z140,z1,z2]),(0,[z8,z0,z12,z2,z3,z6]),(0,[z827,z1,z2,z3,z4,z6])],[(0,[z0,z286,z1,z380,z2,z6]),(0,[z0,z1,z2,z828,z3,z6]),(0,[z0,z1,z16,z2,z4,z247]),(0,[z0,z1,z560,z158,z4,z43])],[(0,[z55,z213,z1,z79,z4,z6]),(0,[z78,z0,z1,z2,z3,z4]),(0,[z0,z2,z245,z264,z3,z6]),(0,[z0,z25,z2,z87,z4,z6]),(0,[z0,z1,z2,z4,z829,z6])],[(0,[z0,z25,z2,z189,z4,z6]),(0,[z55,z0,z1,z2,z47,z6]),(0,[z338,z0,z17,z1,z2,z6]),(0,[z8,z252,z0,z1,z2,z3])],[(0,[z0,z1,z380,z120,z2,z4]),(0,[z55,z0,z2,z115,z4,z6]),(0,[z0,z1,z2,z4,z171,z43]),(0,[z0,z1,z830,z2,z4,z6]),(0,[z0,z1,z708,z3,z4,z6])]],
   [[(0,[z213,z1,z214,z79,z3,z4]),(0,[z0,z319,z1,z2,z108,z3]),(0,[z0,z219,z1,z313,z4,z6])],[(0,[z0,z1,z2,z3,z831,z6]),(0,[z0,z1,z2,z832,z4,z6]),(0,[z8,z391,z0,z1,z2,z3]),(0,[z8,z0,z25,z2,z4,z6]),(0,[z0,z1,z2,z833,z4,z6])],[(0,[z351,z0,z1,z2,z214,z3]),(0,[z8,z0,z512,z2,z3,z6]),(0,[z354,z321,z1,z2,z3,z6]),(0,[z76,z0,z1,z720,z2,z3])],[(0,[z0,z834,z1,z2,z4,z6]),(0,[z0,z68,z1,z108,z3,z4]),(0,[z14,z0,z1,z4,z302,z6])],[(0,[z0,z1,z2,z214,z264,z3]),(0,[z8,z0,z2,z3,z6,z520])],[(0,[z0,z1,z2,z3,z4,z6]),(0,[z0,z1,z3,z473,z4,z6])],[(0,[z0,z1,z835,z3,z4,z6]),(0,[z0,z1,z2,z836,z4,z6]),(0,[z0,z837,z1,z2,z4,z6])],[(0,[z32,z0,z1,z380,z4,z6]),(0,[z55,z0,z2,z258,z117,z6]),(0,[z0,z17,z1,z560,z4,z6])],[(0,[z148,z398,z26,z2,z3,z4]),(0,[z0,z1,z838,z3,z4,z6]),(0,[z8,z0,z25,z2,z63,z6]),(0,[z8,z0,z68,z177,z3,z6])],[(0,[z0,z1,z2,z3,z839,z4]),(0,[z388,z213,z0,z3,z4,z6]),(0,[z0,z1,z2,z483,z4,z6]),(0,[z0,z1,z40,z2,z483,z4])],[(0,[z148,z8,z0,z25,z2,z6]),(0,[z8,z0,z25,z25,z2,z6]),(0,[z14,z0,z1,z4,z324,z156])],[(0,[z0,z1,z260,z3,z4,z6]),(0,[z0,z1,z2,z840,z4,z6]),(0,[z8,z0,z699,z2,z3,z6]),(0,[z0,z1,z841,z2,z4,z6]),(0,[z0,z1,z2,z4,z6,z842])],[(0,[z148,z26,z2,z3,z4,z6]),(0,[z0,z27,z25,z1,z2,z6]),(0,[z55,z0,z224,z2,z4,z6]),(0,[z55,z0,z1,z2,z6,z205]),(0,[z843,z0,z1,z2,z3,z6])],[(0,[z55,z0,z1,z2,z93,z116]),(0,[z0,z1,z844,z2,z4,z6])],[(0,[z0,z1,z2,z3,z845,z6]),(0,[z0,z327,z1,z2,z3,z6]),(0,[z846,z0,z1,z2,z3,z6])],[(0,[z0,z1,z2,z3,z4,z847]),(0,[z1,z36,z2,z167,z4,z6]),(0,[z391,z1,z2,z167,z3,z4])]],
   [[(0,[z0,z848,z2,z3,z4,z6]),(0,[z8,z0,z2,z377,z3,z6]),(0,[z0,z12,z1,z424,z2,z6]),(0,[z14,z0,z1,z4,z335,z6])],[(0,[z0,z849,z1,z2,z3,z6]),(0,[z8,z22,z1,z2,z3,z23]),(0,[z90,z0,z12,z1,z2,z15]),(0,[z200,z2,z3,z4,z253,z112])],[(0,[z0,z1,z2,z3,z4,z850]),(0,[z166,z68,z1,z3,z4,z6]),(0,[z76,z0,z428,z2,z3,z6])],[(0,[z0,z1,z851,z3,z4,z6]),(0,[z8,z398,z0,z1,z2,z3]),(0,[z0,z1,z852,z2,z4,z6])],[(0,[z8,z56,z0,z25,z2,z6]),(0,[z853,z0,z1,z2,z3,z6]),(0,[z854,z0,z1,z2,z3,z4]),(0,[z0,z1,z720,z2,z3,z4])],[(0,[z0,z1,z2,z158,z4,z191])],[(0,[z855,z0,z1,z2,z3,z4]),(0,[z8,z0,z25,z2,z158,z6]),(0,[z0,z25,z2,z494,z4,z6]),(0,[z8,z0,z1,z424,z2,z6]),(0,[z0,z12,z188,z2,z3,z6]),(0,[z0,z1,z2,z856,z3,z6])],[(0,[z0,z1,z2,z3,z857,z6]),(0,[z55,z0,z1,z2,z214,z4]),(0,[z0,z1,z2,z3,z858,z6]),(0,[z0,z1,z2,z312,z250,z6])],[(0,[z0,z1,z2,z859,z3,z6]),(0,[z0,z860,z1,z2,z4,z6]),(0,[z0,z25,z291,z2,z4,z6]),(0,[z0,z1,z402,z2,z4,z6])],[(0,[z0,z1,z2,z3,z294,z6]),(0,[z0,z1,z861,z2,z4,z6]),(0,[z8,z0,z2,z532,z3,z6]),(0,[z0,z1,z2,z51,z238,z4])],[(0,[z0,z1,z380,z260,z4,z6]),(0,[z8,z0,z25,z2,z93,z6]),(0,[z8,z0,z2,z3,z6,z85])],[(0,[z32,z0,z286,z1,z3,z6]),(0,[z8,z0,z25,z2,z75,z6]),(0,[z0,z1,z2,z6,z116,z187])],[(0,[z0,z1,z2,z862,z3,z4]),(0,[z0,z25,z343,z2,z4,z6]),(0,[z0,z1,z863,z3,z4,z6]),(0,[z0,z25,z1,z2,z864,z6]),(0,[z1,z2,z136,z4,z253,z6]),(0,[z0,z865,z2,z3,z4,z6]),(0,[z0,z1,z2,z866,z4,z6])],[(0,[z0,z1,z2,z3,z867,z6]),(0,[z0,z1,z2,z4,z6,z868]),(0,[z0,z1,z2,z3,z356,z116])],[],[(0,[z0,z319,z1,z36,z2,z6]),(0,[z0,z1,z869,z3,z4,z6]),(0,[z0,z12,z2,z3,z702,z6]),(0,[z0,z1,z141,z2,z4,z324]),(0,[z0,z1,z2,z856,z228,z6])]],
   [[(0,[z0,z12,z1,z380,z2,z6]),(0,[z24,z8,z0,z25,z2,z6]),(0,[z0,z1,z2,z870,z4,z6]),(0,[z0,z1,z2,z4,z6,z871])],[(0,[z0,z1,z2,z872,z4,z6]),(0,[z8,z0,z72,z2,z3,z6])],[(0,[z0,z1,z2,z4,z6,z873]),(0,[z24,z166,z37,z3,z4,z6]),(0,[z55,z0,z1,z2,z4,z874]),(0,[z60,z0,z142,z2,z77,z4])],[(0,[z351,z381,z0,z1,z2,z6]),(0,[z0,z1,z2,z4,z875,z6]),(0,[z8,z0,z25,z2,z146,z6]),(0,[z55,z8,z0,z12,z2,z6])],[(0,[z0,z1,z2,z876,z4,z6]),(0,[z0,z1,z743,z3,z4,z6]),(0,[z8,z354,z1,z2,z3,z6]),(0,[z137,z0,z1,z314,z3,z4]),(0,[z0,z428,z2,z228,z4,z6])],[(0,[z0,z877,z1,z2,z3,z6])],[(0,[z0,z1,z878,z2,z3,z4]),(0,[z8,z0,z1,z380,z2,z6]),(0,[z60,z0,z99,z2,z3,z4]),(0,[z879,z1,z2,z3,z4,z6])],[(0,[z0,z1,z880,z2,z3,z6]),(0,[z321,z1,z2,z3,z253,z6])],[(0,[z398,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z881,z4,z6]),(0,[z334,z0,z1,z273,z4,z6]),(0,[z0,z12,z2,z3,z243,z6])],[(0,[z0,z1,z2,z3,z882,z4]),(0,[z8,z0,z25,z2,z348,z6])],[(0,[z148,z883,z2,z3,z4,z6]),(0,[z0,z2,z863,z3,z4,z6])],[(0,[z0,z1,z884,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z885]),(0,[z0,z1,z886,z3,z4,z6]),(0,[z0,z1,z2,z887,z3,z6]),(0,[z8,z8,z0,z25,z2,z6])],[(0,[z0,z1,z2,z411,z264,z6]),(0,[z55,z0,z1,z2,z108,z4])],[(0,[z67,z1,z2,z526,z75,z6])],[(0,[z388,z103,z2,z3,z4,z6]),(0,[z0,z25,z2,z245,z4,z6]),(0,[z83,z8,z0,z25,z2,z6]),(0,[z8,z14,z0,z1,z156,z6]),(0,[z0,z1,z136,z473,z4,z6])],[(0,[z8,z0,z200,z2,z3,z112])]],
   [[(0,[z55,z0,z1,z2,z312,z6]),(0,[z0,z1,z2,z4,z6,z888])],[(0,[z0,z12,z1,z2,z250,z6]),(0,[z8,z0,z25,z2,z273,z6]),(0,[z25,z1,z2,z4,z253,z6]),(0,[z0,z1,z2,z3,z889,z6])],[(0,[z0,z1,z3,z890,z4,z6]),(0,[z0,z1,z891,z2,z4,z6])],[(0,[z0,z1,z2,z892,z4,z6]),(0,[z0,z25,z1,z2,z4,z893]),(0,[z55,z0,z1,z894,z4,z6]),(0,[z0,z1,z141,z4,z718,z6])],[(0,[z0,z1,z2,z895,z4,z6])],[(0,[z0,z1,z2,z4,z6,z896]),(0,[z213,z1,z79,z3,z4,z6]),(0,[z0,z1,z2,z897,z4,z6]),(0,[z8,z0,z2,z485,z3,z6]),(0,[z0,z1,z111,z136,z4,z6])],[(0,[z0,z1,z898,z2,z3,z6]),(0,[z55,z0,z1,z120,z2,z4]),(0,[z0,z1,z2,z3,z899,z6]),(0,[z429,z22,z1,z2,z3,z4]),(0,[z8,z0,z301,z2,z3,z6])],[(0,[z0,z1,z2,z4,z6,z900]),(0,[z8,z0,z1,z2,z250,z6]),(0,[z8,z0,z1,z2,z3,z247])],[(0,[z0,z2,z3,z901,z4,z6]),(0,[z0,z1,z2,z902,z4,z6])],[(0,[z388,z0,z2,z411,z4,z6]),(0,[z55,z0,z1,z2,z119,z6])],[(0,[z0,z1,z36,z2,z4,z6]),(0,[z8,z0,z25,z2,z117,z6]),(0,[z0,z1,z2,z158,z4,z304]),(0,[z903,z0,z1,z2,z3,z6]),(0,[z0,z12,z19,z2,z3,z6]),(0,[z106,z0,z1,z13,z3,z247])],[(0,[z148,z380,z26,z2,z4,z6]),(0,[z510,z0,z25,z2,z4,z6]),(0,[z55,z50,z0,z1,z2,z6]),(0,[z0,z1,z142,z2,z119,z6]),(0,[z904,z0,z1,z2,z4,z6])],[(0,[z381,z0,z1,z2,z214,z4])],[(0,[z55,z24,z0,z37,z4,z6]),(0,[z0,z1,z2,z3,z4,z905])],[],[(0,[z148,z236,z2,z3,z4,z6]),(0,[z0,z2,z3,z31,z123,z6])]],
   [[(0,[z0,z1,z2,z906,z3,z6])],[(0,[z907,z0,z1,z2,z4,z6]),(0,[z148,z286,z26,z2,z3,z6])],[(0,[z78,z381,z0,z1,z2,z4]),(0,[z908,z0,z2,z3,z4,z6]),(0,[z0,z1,z2,z909,z4,z6]),(0,[z0,z1,z2,z4,z6,z910]),(0,[z0,z2,z162,z109,z4,z6]),(0,[z137,z0,z1,z2,z3,z205])],[],[(0,[z388,z0,z12,z2,z3,z6]),(0,[z60,z8,z0,z25,z2,z6]),(0,[z0,z428,z2,z3,z4,z6]),(0,[z0,z2,z3,z77,z769,z4]),(0,[z0,z1,z141,z506,z4,z6])],[(0,[z911,z388,z0,z2,z4,z6]),(0,[z912,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z913,z4,z6])],[(0,[z0,z1,z2,z914,z4,z6]),(0,[z0,z200,z2,z3,z503,z112])],[(0,[z915,z0,z1,z2,z4,z6])],[(0,[z8,z0,z25,z2,z6,z23])],[],[(0,[z388,z0,z25,z2,z4,z6]),(0,[z0,z2,z733,z3,z4,z6]),(0,[z55,z0,z1,z2,z6,z916])],[(0,[z0,z2,z245,z3,z4,z6]),(0,[z55,z0,z514,z2,z4,z6]),(0,[z464,z1,z2,z63,z4,z6]),(0,[z0,z1,z2,z3,z917,z6])],[(0,[z0,z72,z1,z2,z18,z6])],[(0,[z918,z0,z1,z3,z4,z6])],[(0,[z0,z1,z919,z2,z4,z6]),(0,[z0,z920,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z921,z6]),(0,[z0,z1,z2,z44,z158,z43])],[(0,[z0,z1,z2,z922,z4,z6]),(0,[z923,z0,z1,z2,z3,z6]),(0,[z0,z25,z2,z733,z4,z6])]],
   [[(0,[z0,z1,z120,z2,z3,z4]),(0,[z67,z1,z2,z608,z75,z6]),(0,[z924,z0,z1,z2,z4,z6]),(0,[z24,z0,z37,z3,z4,z6]),(1,[z0,z1,z2,z856,z6])],[(0,[z55,z0,z1,z260,z4,z6]),(0,[z0,z1,z894,z3,z4,z6]),(0,[z55,z0,z2,z91,z4,z6])],[(0,[z0,z1,z925,z3,z4,z6]),(0,[z0,z926,z1,z2,z3,z4]),(0,[z8,z0,z25,z2,z110,z6]),(0,[z0,z1,z424,z2,z4,z6]),(0,[z0,z1,z2,z158,z205,z43])],[(0,[z0,z1,z927,z2,z4,z6])],[(0,[z0,z1,z2,z3,z503,z6]),(0,[z0,z1,z3,z473,z503,z6]),(0,[z0,z1,z16,z2,z4,z6])],[(0,[z0,z1,z2,z3,z4,z928]),(0,[z0,z25,z1,z2,z6,z929]),(0,[z0,z25,z553,z2,z4,z6])],[(0,[z0,z1,z2,z930,z3,z6]),(0,[z0,z1,z931,z2,z4,z6]),(0,[z354,z1,z2,z433,z4,z6])],[(0,[z0,z1,z3,z932,z4,z6]),(0,[z0,z1,z2,z3,z4,z933]),(0,[z55,z1,z2,z4,z253,z6]),(0,[z55,z0,z1,z2,z51,z4]),(0,[z0,z12,z1,z2,z11,z6])],[(0,[z0,z1,z2,z3,z934,z6])],[(0,[z0,z1,z2,z935,z3,z6]),(0,[z0,z1,z2,z3,z4,z936]),(0,[z0,z12,z2,z109,z6,z344])],[(0,[z22,z1,z132,z2,z3,z4]),(0,[z0,z200,z111,z3,z4,z112])],[(0,[z340,z0,z286,z1,z2,z6]),(0,[z0,z1,z2,z937,z4,z6]),(0,[z0,z1,z2,z3,z938,z6])],[(0,[z0,z1,z2,z812,z4,z6]),(0,[z0,z1,z2,z411,z4,z6]),(0,[z0,z1,z939,z2,z4,z6])],[(0,[z213,z549,z1,z3,z4,z6]),(0,[z0,z319,z25,z1,z2,z6]),(0,[z8,z0,z1,z2,z11,z6])],[(0,[z0,z1,z940,z2,z3,z4]),(0,[z166,z12,z1,z2,z3,z6]),(0,[z8,z0,z2,z3,z6,z251]),(0,[z941,z0,z1,z2,z3,z4])],[(0,[z0,z200,z639,z2,z3,z4]),(0,[z0,z200,z25,z2,z4,z112]),(0,[z0,z942,z1,z2,z3,z6])]],
   [[(0,[z0,z1,z2,z943,z4,z6]),(0,[z0,z2,z3,z31,z4,z6]),(0,[z0,z1,z944,z3,z4,z6])],[(0,[z8,z166,z1,z2,z3,z6]),(0,[z0,z327,z25,z1,z2,z6]),(0,[z8,z0,z1,z2,z3,z796]),(0,[z0,z48,z1,z2,z3,z155])],[(0,[z0,z1,z2,z945,z4,z6]),(0,[z22,z12,z1,z2,z3,z23]),(0,[z166,z1,z2,z130,z3,z6]),(0,[z8,z0,z25,z177,z2,z6]),(0,[z118,z8,z0,z25,z2,z6])],[(0,[z56,z883,z2,z3,z4,z6]),(0,[z351,z0,z2,z245,z3,z6]),(0,[z67,z1,z2,z212,z3,z6]),(0,[z90,z0,z1,z2,z15,z4])],[],[(0,[z0,z286,z1,z2,z3,z6]),(0,[z0,z286,z1,z120,z2,z3]),(0,[z8,z0,z239,z25,z2,z6])],[(0,[z0,z25,z1,z2,z214,z4])],[(0,[z8,z0,z25,z2,z619,z6]),(0,[z0,z1,z2,z228,z6,z251]),(0,[z570,z0,z1,z206,z4,z6])],[(0,[z946,z0,z1,z3,z4,z6])],[(0,[z398,z0,z27,z1,z2,z3]),(0,[z0,z1,z2,z3,z4,z947]),(0,[z0,z25,z1,z948,z4,z6]),(0,[z90,z0,z1,z560,z3,z4])],[(0,[z0,z12,z1,z2,z214,z3]),(0,[z1,z2,z949,z3,z4,z6]),(0,[z0,z25,z1,z2,z4,z950]),(0,[z14,z0,z1,z40,z158,z4])],[(0,[z138,z8,z0,z25,z2,z6])],[(0,[z0,z1,z951,z2,z4,z6]),(0,[z1,z2,z63,z799,z4,z6]),(0,[z391,z0,z319,z1,z2,z3]),(0,[z0,z12,z200,z2,z3,z112])],[(0,[z0,z1,z2,z3,z6,z952]),(0,[z67,z25,z1,z2,z75,z6]),(0,[z8,z0,z25,z428,z2,z6]),(1,[z14,z0,z1,z4,z324])],[(0,[z0,z1,z2,z953,z4,z6]),(0,[z0,z1,z2,z3,z954,z6]),(0,[z0,z1,z2,z10,z312,z6])],[]],
   [[(0,[z148,z340,z26,z2,z4,z6]),(0,[z0,z1,z2,z955,z4,z6]),(0,[z8,z0,z1,z2,z214,z3]),(0,[z252,z0,z12,z1,z2,z3])],[(0,[z1,z2,z130,z167,z3,z6]),(0,[z808,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z956,z4,z6]),(0,[z8,z0,z25,z2,z35,z6]),(0,[z957,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z958,z3,z6])],[(0,[z0,z1,z2,z959,z3,z6]),(0,[z0,z17,z428,z2,z3,z6])],[(0,[z351,z0,z25,z1,z2,z6]),(0,[z55,z0,z1,z2,z4,z324]),(0,[z0,z12,z1,z2,z3,z247])],[(0,[z0,z1,z2,z960,z4,z6]),(0,[z0,z1,z2,z961,z3,z4]),(0,[z962,z0,z1,z2,z4,z6]),(0,[z55,z0,z207,z2,z4,z6]),(0,[z0,z1,z2,z3,z614,z116]),(0,[z0,z1,z2,z963,z3,z6])],[(0,[z0,z1,z2,z964,z3,z4]),(0,[z351,z78,z0,z1,z2,z3]),(0,[z0,z1,z2,z965,z3,z4]),(0,[z0,z1,z966,z2,z4,z6]),(0,[z1,z2,z3,z4,z967,z6]),(0,[z0,z968,z1,z2,z3,z6])],[(0,[z55,z0,z27,z1,z2,z6]),(0,[z8,z90,z0,z25,z2,z6]),(0,[z0,z200,z2,z3,z769,z4]),(0,[z0,z1,z969,z2,z4,z6]),(0,[z0,z970,z1,z2,z3,z6])],[(0,[z104,z12,z1,z2,z35,z6]),(0,[z0,z971,z1,z2,z3,z6]),(0,[z391,z0,z25,z1,z2,z4]),(0,[z0,z1,z2,z3,z864,z6])],[(0,[z67,z1,z2,z3,z972,z6]),(0,[z0,z1,z720,z2,z3,z116])],[],[(0,[z398,z0,z25,z1,z2,z4]),(0,[z0,z1,z2,z3,z973,z6]),(0,[z0,z12,z202,z2,z3,z6]),(0,[z0,z1,z40,z3,z974,z4]),(0,[z0,z1,z40,z483,z4,z41])],[(0,[z975,z388,z0,z2,z4,z6]),(0,[z1,z2,z3,z4,z976,z6]),(0,[z0,z1,z2,z977,z4,z6]),(0,[z8,z0,z2,z978,z3,z6]),(0,[z0,z1,z2,z979,z4,z6]),(0,[z0,z980,z1,z2,z3,z6])],[(0,[z0,z1,z3,z981,z4,z6]),(0,[z982,z0,z1,z2,z4,z6]),(0,[z983,z0,z1,z2,z4,z6]),(0,[z372,z8,z0,z25,z2,z6]),(0,[z0,z17,z1,z2,z567,z6])],[(0,[z0,z883,z2,z3,z4,z6]),(0,[z0,z984,z1,z2,z3,z6]),(0,[z24,z0,z319,z37,z3,z6]),(0,[z55,z0,z1,z2,z195,z6]),(0,[z0,z1,z2,z985,z3,z6]),(0,[z0,z1,z986,z3,z4,z6])],[(0,[z0,z1,z2,z4,z987,z6]),(0,[z8,z67,z0,z25,z2,z6]),(0,[z0,z12,z1,z2,z10,z6]),(0,[z8,z0,z633,z2,z3,z6])]],
   [[(1,[z388,z213,z3,z4,z6]),(0,[z375,z1,z2,z3,z75,z6]),(0,[z0,z1,z988,z2,z4,z6]),(0,[z55,z0,z2,z323,z4,z6]),(0,[z0,z1,z2,z228,z84,z6]),(0,[z989,z1,z2,z3,z4,z6]),(0,[z990,z0,z1,z2,z3,z6])],[(0,[z0,z2,z214,z245,z3,z4]),(0,[z0,z1,z2,z991,z4,z6]),(0,[z0,z1,z2,z992,z4,z6]),(0,[z55,z0,z2,z117,z123,z6])],[(0,[z78,z0,z2,z245,z3,z4]),(0,[z0,z1,z2,z993,z4,z6]),(0,[z8,z0,z25,z2,z6,z85]),(0,[z76,z0,z1,z2,z6,z187])],[(0,[z1,z2,z994,z3,z4,z6]),(0,[z0,z1,z995,z2,z4,z6]),(0,[z137,z0,z1,z457,z3,z4])],[],[(0,[z0,z1,z996,z3,z4,z6]),(0,[z8,z0,z1,z2,z10,z6]),(0,[z55,z8,z0,z1,z2,z6]),(0,[z0,z25,z2,z59,z4,z6]),(0,[z8,z0,z1,z2,z6,z284]),(0,[z0,z428,z2,z4,z6,z43])],[(0,[z997,z0,z1,z2,z4,z6]),(0,[z24,z8,z0,z37,z3,z6]),(0,[z0,z12,z1,z2,z263,z6]),(0,[z0,z1,z2,z998,z3,z6])],[(0,[z0,z12,z1,z747,z2,z6]),(0,[z0,z1,z708,z3,z114,z6])],[(0,[z148,z55,z26,z2,z4,z6]),(0,[z0,z1,z2,z999,z4,z6]),(0,[z8,z0,z1,z142,z2,z6])],[(0,[z0,z12,z1,z2,z3,z6]),(0,[z104,z1,z2,z35,z4,z6]),(0,[z229,z1,z2,z63,z4,z6]),(0,[z8,z0,z25,z2,z114,z6]),(0,[z137,z0,z25,z1,z88,z4]),(0,[z0,z1,z2,z3,z4,z1000]),(0,[z1001,z0,z1,z2,z3,z6]),(0,[z0,z1002,z2,z3,z4,z6]),(0,[z90,z0,z1,z2,z604,z4])],[(0,[z148,z260,z26,z3,z4,z6]),(0,[z0,z1,z2,z1003,z4,z6]),(0,[z1004,z0,z1,z2,z3,z4])],[(0,[z55,z78,z0,z1,z2,z4]),(0,[z0,z12,z1,z402,z2,z6]),(0,[z8,z0,z140,z25,z2,z6]),(0,[z8,z1,z2,z3,z253,z6])],[(0,[z55,z0,z12,z25,z2,z6]),(0,[z8,z0,z1,z2,z263,z6])],[(0,[z0,z2,z3,z1005,z4,z6]),(0,[z0,z1,z2,z130,z3,z6]),(0,[z8,z90,z0,z1,z2,z15])],[(0,[z1006,z0,z1,z2,z3,z4])],[(0,[z8,z0,z1,z2,z3,z6]),(0,[z8,z0,z296,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z893]),(0,[z0,z1,z2,z4,z6,z1007]),(0,[z0,z12,z1,z3,z169,z6])]],
   [[(0,[z8,z34,z1,z2,z63,z6]),(0,[z0,z25,z1,z2,z47,z6]),(0,[z55,z903,z0,z1,z2,z6])],[(0,[z8,z381,z0,z1,z2,z6]),(0,[z8,z0,z1,z402,z2,z6]),(0,[z0,z1,z1008,z3,z4,z6])],[(0,[z0,z1,z2,z3,z4,z1009]),(0,[z0,z25,z2,z47,z59,z6]),(0,[z0,z25,z2,z4,z6,z344]),(0,[z8,z0,z538,z2,z3,z6]),(0,[z106,z0,z1,z13,z3,z6]),(0,[z0,z1,z2,z3,z974,z4])],[(0,[z78,z0,z25,z1,z2,z4]),(0,[z0,z2,z3,z1010,z4,z6]),(0,[z0,z428,z2,z35,z4,z6]),(0,[z1,z2,z3,z4,z1011,z6])],[],[(0,[z1012,z0,z1,z2,z4,z6]),(0,[z166,z177,z2,z3,z4,z6]),(0,[z8,z0,z1,z3,z169,z6])],[(0,[z69,z1,z120,z2,z3,z4]),(0,[z0,z1,z2,z1013,z3,z6]),(0,[z416,z0,z1,z2,z100,z4])],[(0,[z154,z0,z25,z2,z4,z6])],[(0,[z0,z428,z2,z228,z3,z6])],[(0,[z55,z388,z0,z2,z4,z6]),(0,[z0,z1014,z2,z3,z4,z6])],[],[(0,[z0,z1,z1015,z2,z4,z6]),(0,[z0,z1,z2,z1016,z3,z6])],[],[(0,[z0,z12,z201,z2,z3,z6]),(1,[z0,z1,z2,z902,z4]),(0,[z0,z1,z2,z93,z116,z187])],[(0,[z1017,z388,z0,z2,z3,z6]),(0,[z0,z12,z1,z36,z2,z6]),(0,[z8,z0,z25,z550,z2,z6]),(0,[z0,z25,z1,z2,z6,z205]),(0,[z0,z1,z2,z1018,z4,z6])],[(0,[z0,z25,z1,z2,z93,z116])]],
   [[(0,[z1,z2,z1019,z3,z4,z6]),(0,[z83,z0,z1,z2,z6,z251]),(0,[z0,z1020,z1,z2,z3,z6])],[(0,[z391,z0,z1,z2,z130,z3]),(0,[z354,z25,z1,z2,z4,z6]),(0,[z55,z0,z1,z113,z114,z6]),(0,[z0,z1,z361,z3,z114,z6])],[(0,[z8,z76,z0,z25,z2,z6]),(0,[z55,z0,z2,z117,z4,z6]),(0,[z664,z0,z12,z2,z3,z6]),(0,[z0,z1,z2,z3,z1021,z6])],[(0,[z0,z1,z40,z3,z4,z191])],[(0,[z0,z1022,z2,z3,z4,z6]),(0,[z8,z0,z1,z36,z2,z6]),(0,[z14,z0,z1,z434,z4,z6]),(0,[z0,z1023,z1,z2,z3,z6])],[(0,[z0,z1,z2,z1024,z4,z6]),(0,[z351,z0,z1,z2,z411,z6]),(0,[z0,z863,z37,z3,z4,z6]),(0,[z60,z0,z2,z3,z769,z4]),(0,[z0,z1,z2,z3,z4,z1025])],[(1,[z148,z32,z3,z4,z6]),(0,[z0,z1,z141,z203,z4,z6])],[(0,[z1,z402,z2,z167,z4,z6]),(0,[z334,z8,z0,z25,z2,z6]),(0,[z0,z1,z3,z169,z4,z6])],[(0,[z148,z12,z26,z2,z3,z6]),(0,[z0,z327,z25,z2,z59,z6])],[(0,[z0,z1,z3,z1026,z4,z6])],[(0,[z0,z12,z1,z2,z162,z6]),(0,[z0,z321,z200,z2,z3,z112])],[(0,[z0,z1,z2,z3,z4,z1027]),(0,[z0,z1,z111,z3,z4,z6]),(0,[z0,z25,z1,z1028,z4,z6]),(0,[z0,z1,z2,z1029,z4,z6])],[(0,[z213,z12,z1,z79,z3,z6]),(0,[z0,z1,z2,z419,z6,z46])],[(0,[z0,z1,z560,z2,z158,z4])],[(0,[z78,z0,z1,z2,z264,z3]),(0,[z1,z2,z108,z167,z3,z4]),(0,[z8,z0,z1,z2,z977,z6]),(0,[z0,z12,z1,z111,z3,z6]),(0,[z0,z2,z31,z4,z6,z344]),(0,[z1030,z1,z2,z3,z4,z6])],[(0,[z8,z0,z246,z2,z3,z6]),(0,[z0,z1,z1031,z2,z4,z6]),(0,[z90,z0,z1,z2,z100,z4]),(0,[z0,z12,z428,z2,z3,z6])]],
   [[(0,[z340,z0,z1,z2,z4,z6]),(0,[z0,z27,z1,z260,z3,z6]),(0,[z8,z0,z1,z2,z162,z6]),(0,[z0,z12,z1,z2,z6,z344])],[(0,[z0,z428,z2,z63,z4,z6]),(0,[z0,z1,z2,z3,z6,z929]),(0,[z55,z0,z197,z2,z4,z6])],[],[(0,[z104,z1,z2,z799,z4,z6]),(0,[z24,z0,z147,z3,z4,z6]),(0,[z50,z0,z1,z2,z6,z284])],[(0,[z0,z1,z1032,z2,z4,z6]),(0,[z0,z1,z2,z1033,z4,z6]),(0,[z8,z0,z1,z111,z3,z6]),(0,[z1034,z1,z2,z3,z4,z6])],[(0,[z0,z1,z2,z1035,z4,z6]),(0,[z8,z0,z428,z2,z3,z6])],[(0,[z0,z1036,z1,z2,z3,z6]),(0,[z0,z2,z245,z955,z4,z6]),(0,[z0,z1,z2,z1037,z4,z6]),(0,[z139,z0,z1,z203,z4,z6]),(0,[z8,z0,z1,z2,z6,z344]),(0,[z0,z12,z2,z3,z6,z763]),(0,[z50,z0,z1,z142,z2,z6])],[(0,[z0,z12,z1,z560,z3,z6]),(0,[z0,z1,z111,z3,z503,z6])],[(0,[z0,z286,z25,z1,z2,z6]),(0,[z0,z2,z3,z1038,z4,z6]),(0,[z8,z0,z25,z2,z3,z6])],[(0,[z34,z299,z1,z2,z4,z6]),(0,[z0,z1,z2,z1039,z3,z6]),(0,[z83,z0,z1,z2,z84,z6]),(0,[z60,z50,z0,z2,z3,z77]),(0,[z1040,z0,z1,z2,z3,z6]),(0,[z0,z1041,z2,z3,z4,z6]),(0,[z1042,z0,z1,z2,z3,z4])],[(0,[z76,z0,z140,z25,z1,z2]),(0,[z8,z0,z652,z2,z3,z6]),(0,[z0,z1,z40,z3,z4,z41])],[(0,[z0,z25,z2,z702,z4,z6])],[(0,[z8,z1,z2,z167,z3,z6]),(0,[z0,z1,z2,z47,z3,z6]),(0,[z55,z0,z12,z2,z117,z6]),(0,[z8,z0,z2,z3,z6,z763]),(0,[z252,z0,z1,z2,z3,z4])],[(0,[z0,z1,z2,z1043,z3,z6]),(0,[z55,z0,z2,z485,z4,z6]),(0,[z8,z0,z1,z560,z3,z6]),(0,[z50,z0,z1,z2,z3,z6]),(0,[z60,z0,z587,z2,z3,z4]),(0,[z0,z1,z2,z51,z3,z4]),(0,[z0,z17,z538,z1,z2,z6])],[(0,[z0,z1,z1044,z3,z4,z6]),(1,[z24,z166,z3,z4,z6]),(0,[z0,z25,z1,z2,z108,z4]),(0,[z14,z0,z1,z3,z4,z324]),(0,[z0,z1,z3,z1045,z4,z6])],[(0,[z0,z1,z2,z1046,z3,z6]),(0,[z0,z1,z1047,z2,z4,z6]),(0,[z0,z1048,z1,z2,z4,z6])]],
   [[(0,[z0,z2,z245,z4,z6,z900]),(0,[z55,z0,z319,z1,z2,z6]),(0,[z1049,z1,z2,z3,z4,z6]),(0,[z60,z8,z0,z2,z3,z77]),(1,[z0,z1,z3,z974,z4])],[(0,[z0,z1,z2,z799,z4,z6]),(0,[z0,z1,z3,z1050,z4,z6]),(0,[z8,z0,z25,z2,z228,z6])],[(0,[z0,z12,z1,z2,z108,z3]),(0,[z0,z25,z1,z2,z312,z6]),(0,[z0,z25,z665,z2,z4,z6]),(0,[z0,z12,z1,z2,z1051,z6]),(0,[z0,z12,z1,z2,z6,z284]),(0,[z0,z1,z2,z3,z4,z1052]),(0,[z0,z1,z1053,z2,z4,z6]),(0,[z0,z1054,z1,z2,z4,z6])],[(0,[z911,z0,z1,z2,z4,z6]),(0,[z0,z1,z141,z688,z4,z6])],[(0,[z351,z213,z1,z79,z3,z6]),(0,[z78,z0,z1,z2,z411,z4])],[(0,[z1055,z1,z2,z3,z4,z6]),(0,[z0,z12,z1,z142,z2,z6]),(0,[z0,z1,z782,z2,z4,z6]),(0,[z0,z1056,z1,z2,z4,z6]),(0,[z0,z1,z2,z902,z158,z4])],[(0,[z0,z1057,z2,z3,z4,z6]),(0,[z0,z1,z2,z130,z108,z3]),(0,[z8,z0,z25,z2,z6,z251]),(0,[z0,z1,z2,z3,z4,z950]),(1,[z0,z1,z708,z3,z6])],[(0,[z8,z0,z25,z26,z2,z6]),(0,[z0,z1,z2,z3,z4,z1058]),(0,[z8,z0,z1,z2,z3,z905]),(0,[z8,z0,z1,z2,z483,z6]),(0,[z14,z0,z1,z2,z6,z205]),(0,[z0,z1,z560,z158,z4,z6])],[(0,[z0,z25,z1,z120,z2,z4]),(0,[z55,z0,z1,z2,z270,z6]),(0,[z8,z0,z1,z2,z108,z3]),(0,[z559,z0,z1,z40,z3,z4])],[(0,[z67,z1,z2,z3,z75,z6]),(0,[z1059,z0,z1,z2,z4,z6]),(0,[z0,z1,z113,z619,z3,z6])],[(0,[z0,z1,z2,z4,z6,z1060]),(0,[z354,z1,z2,z136,z4,z6])],[(0,[z0,z25,z1,z2,z119,z6]),(0,[z0,z1,z1061,z3,z4,z6])],[(0,[z148,z32,z1,z3,z4,z6]),(0,[z0,z12,z1,z120,z2,z3]),(0,[z0,z1,z2,z1062,z4,z6]),(0,[z76,z0,z1,z2,z285,z3])],[],[(0,[z0,z1,z2,z3,z1063,z6]),(0,[z8,z0,z672,z2,z3,z6]),(0,[z0,z1,z2,z1064,z4,z6]),(0,[z1065,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z6,z648,z46])],[]],
   [[(0,[z0,z1066,z1,z2,z4,z6])],[],[(0,[z8,z0,z1,z120,z2,z3]),(0,[z8,z0,z1,z925,z3,z6])],[(0,[z148,z8,z26,z2,z3,z6])],[(0,[z0,z1,z2,z3,z6,z1067])],[(0,[z388,z213,z79,z3,z4,z6]),(0,[z0,z1068,z1,z2,z3,z6]),(0,[z0,z1,z1069,z3,z4,z6]),(0,[z1070,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1071,z6])],[],[(0,[z0,z1,z1072,z2,z4,z6])],[(0,[z0,z1,z2,z4,z1073,z6]),(0,[z0,z1,z2,z158,z4,z43])],[(0,[z56,z12,z69,z2,z3,z6]),(0,[z0,z1,z2,z1074,z4,z6])],[(0,[z0,z1,z1075,z2,z3,z6]),(0,[z1,z2,z167,z3,z4,z6]),(0,[z0,z12,z1,z40,z3,z41]),(0,[z0,z17,z1,z2,z190,z6]),(0,[z0,z1076,z1,z2,z3,z6])],[(0,[z8,z0,z1,z2,z526,z6]),(0,[z55,z0,z2,z377,z4,z6]),(0,[z0,z1,z410,z13,z3,z6]),(0,[z0,z1,z2,z708,z3,z6])],[(0,[z0,z1077,z1,z2,z3,z6]),(0,[z55,z22,z1,z2,z4,z23]),(0,[z0,z19,z25,z2,z4,z6]),(0,[z420,z0,z1,z2,z6,z46])],[(0,[z213,z78,z1,z79,z3,z4]),(0,[z0,z1,z2,z1078,z4,z6])],[(0,[z22,z246,z1,z2,z3,z4]),(0,[z0,z1,z1079,z2,z4,z6]),(0,[z0,z2,z3,z1080,z4,z6]),(0,[z0,z1,z40,z667,z3,z4])],[(0,[z0,z1,z1081,z2,z4,z6]),(0,[z0,z1,z1082,z3,z4,z6]),(0,[z24,z0,z1,z108,z3,z4]),(0,[z0,z1083,z1,z2,z4,z6]),(0,[z8,z0,z25,z2,z84,z6])]],
   [[(0,[z0,z1,z380,z2,z4,z6]),(0,[z0,z1,z1084,z2,z4,z6]),(0,[z8,z0,z25,z2,z15,z6]),(0,[z0,z1,z822,z3,z4,z6]),(0,[z8,z0,z1,z40,z3,z41])],[(0,[z148,z32,z0,z3,z4,z6])],[(0,[z0,z140,z1,z2,z3,z155])],[(0,[z0,z1,z2,z3,z4,z1085]),(0,[z0,z25,z1,z260,z4,z6]),(0,[z1086,z0,z1,z2,z3,z4]),(0,[z12,z1,z2,z3,z253,z6]),(0,[z0,z1,z2,z119,z6,z284]),(0,[z0,z1,z3,z974,z4,z6])],[(0,[z8,z78,z0,z1,z2,z3]),(0,[z0,z1,z2,z1087,z4,z6]),(0,[z0,z1,z2,z4,z6,z1088]),(0,[z0,z1,z1089,z3,z4,z6])],[(0,[z8,z0,z25,z69,z2,z6]),(0,[z8,z0,z25,z2,z77,z6]),(0,[z282,z0,z1,z367,z3,z6]),(0,[z0,z12,z2,z3,z31,z6]),(0,[z252,z14,z0,z1,z4,z156])],[(0,[z0,z1,z2,z1090,z4,z6]),(0,[z1091,z0,z1,z2,z3,z6])],[(0,[z55,z0,z1,z2,z264,z6])],[(0,[z1092,z0,z2,z3,z4,z6]),(0,[z1093,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z978,z3,z6]),(0,[z8,z0,z1,z141,z146,z6])],[(0,[z0,z1,z1094,z3,z4,z6]),(0,[z8,z0,z25,z2,z79,z6]),(0,[z0,z25,z1,z2,z51,z4]),(0,[z0,z1,z3,z948,z4,z6]),(0,[z8,z0,z25,z141,z2,z6])],[(0,[z8,z34,z0,z25,z2,z6]),(0,[z0,z1,z313,z146,z4,z6]),(0,[z0,z1,z2,z733,z4,z6])],[(0,[z0,z1,z2,z1095,z3,z6]),(0,[z0,z1,z2,z481,z6,z46]),(0,[z664,z0,z25,z2,z4,z6]),(0,[z0,z124,z1,z2,z4,z6]),(0,[z8,z0,z2,z3,z31,z6]),(0,[z0,z1,z2,z18,z856,z6])],[(0,[z24,z0,z122,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1096]),(0,[z0,z1,z2,z1097,z3,z6]),(0,[z1098,z0,z1,z2,z4,z6])],[(0,[z0,z12,z1,z2,z51,z3]),(0,[z1,z2,z3,z4,z1099,z6]),(0,[z178,z0,z1,z2,z158,z4])],[(0,[z0,z1,z2,z1100,z4,z6]),(0,[z0,z72,z428,z2,z3,z6])],[(0,[z55,z0,z1,z2,z4,z717]),(0,[z55,z354,z1,z2,z4,z6]),(0,[z90,z0,z428,z2,z4,z6])]],
   [[(0,[z398,z340,z0,z1,z2,z4]),(0,[z1101,z0,z2,z3,z4,z6]),(0,[z8,z137,z0,z25,z2,z6])],[(0,[z0,z1102,z1,z2,z4,z6]),(0,[z104,z706,z1,z2,z4,z6]),(0,[z0,z1,z2,z4,z250,z6]),(0,[z55,z0,z1,z2,z44,z6]),(0,[z0,z1,z1103,z2,z4,z6])],[(0,[z34,z12,z1,z2,z63,z6])],[(0,[z8,z0,z68,z25,z2,z6]),(0,[z241,z0,z1,z2,z458,z6]),(0,[z55,z0,z1,z473,z4,z6]),(0,[z8,z0,z1,z2,z51,z3]),(0,[z0,z12,z1,z2,z1104,z3]),(0,[z0,z1,z2,z1105,z4,z6]),(0,[z0,z1,z1106,z3,z4,z6])],[(0,[z0,z1,z2,z3,z1107,z6]),(0,[z0,z180,z1,z2,z6,z46])],[(0,[z1108,z0,z1,z2,z4,z6]),(0,[z1109,z0,z1,z2,z3,z6]),(0,[z55,z0,z1,z2,z130,z6]),(0,[z0,z1,z2,z238,z4,z247])],[(0,[z0,z25,z2,z243,z4,z6]),(0,[z55,z0,z1,z2,z123,z6]),(0,[z14,z300,z0,z1,z4,z6])],[(0,[z398,z0,z286,z1,z2,z3]),(0,[z0,z1110,z1,z2,z3,z6]),(1,[z8,z0,z25,z2,z6])],[(0,[z0,z1111,z1,z2,z3,z6]),(0,[z1112,z0,z1,z2,z3,z4]),(0,[z0,z12,z291,z2,z3,z6]),(0,[z0,z1,z2,z3,z4,z1113]),(0,[z0,z1,z2,z4,z6,z1114]),(0,[z0,z1,z2,z3,z769,z4]),(0,[z60,z354,z1,z2,z3,z4])],[(0,[z106,z0,z1,z367,z3,z6])],[(0,[z975,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z1115,z4,z6]),(0,[z55,z0,z200,z2,z4,z112]),(0,[z0,z1,z2,z3,z6,z205]),(0,[z0,z1,z560,z15,z4,z6])],[(0,[z24,z0,z130,z37,z3,z6]),(0,[z0,z25,z1,z2,z1116,z4]),(0,[z1117,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z3,z93,z116])],[(0,[z148,z32,z26,z3,z4,z6]),(0,[z0,z1,z2,z3,z1118,z6])],[(0,[z148,z549,z2,z3,z4,z6]),(0,[z340,z0,z12,z1,z2,z6]),(0,[z0,z1119,z1,z2,z3,z6])],[(0,[z148,z32,z2,z3,z4,z6]),(0,[z8,z0,z25,z103,z2,z6]),(0,[z0,z1120,z1,z2,z4,z6])],[(0,[z1121,z0,z1,z2,z3,z4])]],
   [[(0,[z32,z0,z12,z1,z3,z6]),(0,[z1122,z0,z1,z3,z4,z6])],[(0,[z148,z120,z26,z2,z3,z4]),(0,[z0,z1,z2,z4,z6,z1123]),(0,[z0,z200,z2,z147,z3,z4]),(0,[z0,z428,z141,z2,z4,z6])],[(0,[z74,z8,z0,z25,z2,z6]),(0,[z55,z0,z1,z2,z4,z247]),(0,[z8,z0,z1,z2,z779,z6]),(0,[z0,z12,z1,z762,z2,z6]),(0,[z137,z0,z1,z2,z483,z4])],[(0,[z416,z8,z0,z25,z2,z6]),(0,[z0,z1,z2,z1116,z3,z4])],[(0,[z0,z1,z2,z3,z4,z1124]),(0,[z0,z1,z2,z1125,z3,z4]),(0,[z8,z0,z25,z2,z13,z6]),(0,[z0,z12,z1,z2,z483,z6])],[(0,[z55,z0,z286,z1,z2,z6]),(0,[z0,z1126,z2,z3,z4,z6]),(0,[z0,z2,z3,z6,z763,z85]),(0,[z90,z0,z1,z2,z902,z4])],[(0,[z32,z0,z25,z1,z4,z6]),(0,[z74,z590,z1,z2,z3,z6]),(0,[z0,z25,z1,z2,z4,z324]),(0,[z0,z12,z2,z3,z109,z6])],[(0,[z0,z1127,z1,z2,z4,z6]),(0,[z69,z883,z2,z3,z4,z6]),(0,[z0,z25,z443,z2,z4,z6])],[(0,[z8,z104,z0,z25,z2,z6]),(0,[z137,z0,z1,z3,z88,z4])],[(0,[z8,z0,z25,z2,z6,z41])],[(0,[z0,z1,z2,z3,z1128,z6]),(0,[z0,z2,z3,z1129,z4,z6]),(0,[z1,z2,z799,z35,z4,z6]),(0,[z1130,z1,z2,z3,z4,z6]),(0,[z55,z0,z2,z650,z4,z6]),(0,[z0,z321,z1,z2,z3,z6])],[(0,[z1131,z0,z1,z2,z3,z4]),(0,[z1132,z388,z0,z2,z3,z6])],[(0,[z0,z1,z2,z1133,z4,z6]),(0,[z0,z1,z2,z3,z1134,z6]),(0,[z381,z0,z1,z2,z264,z6]),(0,[z0,z1,z36,z2,z108,z4]),(0,[z0,z1,z2,z1135,z3,z4]),(0,[z8,z0,z426,z25,z2,z6]),(0,[z375,z81,z1,z2,z3,z6])],[(0,[z0,z27,z1,z380,z2,z6]),(0,[z0,z12,z1,z2,z411,z6]),(0,[z0,z200,z2,z433,z4,z112])],[(0,[z0,z12,z2,z245,z3,z6]),(0,[z0,z1,z2,z3,z4,z1136]),(0,[z8,z0,z200,z25,z2,z6]),(0,[z60,z0,z2,z3,z77,z4])],[(0,[z0,z1,z2,z3,z1137,z6])]],
   [[(0,[z0,z1,z2,z3,z4,z874]),(0,[z0,z25,z1,z2,z195,z6]),(0,[z8,z0,z2,z515,z3,z6])],[(0,[z0,z12,z1,z2,z433,z6]),(0,[z0,z12,z124,z1,z2,z6]),(0,[z0,z1,z2,z4,z6,z1138])],[],[(0,[z32,z398,z0,z1,z3,z4]),(0,[z0,z1,z2,z1139,z3,z4]),(0,[z0,z1,z2,z58,z270,z6]),(0,[z8,z0,z1,z2,z411,z6]),(0,[z0,z1,z2,z1140,z4,z6])],[(0,[z8,z0,z2,z245,z3,z6]),(0,[z1,z2,z3,z4,z742,z23]),(0,[z12,z1,z2,z167,z3,z6]),(0,[z0,z2,z3,z109,z6,z763])],[],[(0,[z0,z1,z2,z3,z1141,z6]),(0,[z1142,z0,z1,z2,z3,z6])],[(0,[z55,z0,z1,z2,z4,z6]),(0,[z1143,z0,z1,z2,z3,z4]),(1,[z883,z2,z3,z4,z6]),(1,[z1,z2,z799,z4,z6]),(0,[z55,z0,z296,z2,z4,z6]),(0,[z8,z0,z25,z2,z6,z304]),(0,[z8,z0,z1,z2,z433,z6]),(0,[z8,z0,z355,z2,z3,z6]),(0,[z8,z0,z124,z1,z2,z6]),(0,[z0,z200,z1,z111,z3,z4])],[(0,[z8,z104,z1,z2,z35,z6]),(0,[z0,z12,z1,z2,z526,z6]),(0,[z0,z180,z25,z2,z4,z6])],[(0,[z1,z2,z743,z3,z4,z6]),(0,[z1,z2,z3,z972,z4,z6]),(0,[z0,z1,z142,z2,z4,z6]),(0,[z8,z0,z1,z2,z3,z893])],[(0,[z0,z12,z2,z3,z669,z6]),(0,[z0,z25,z2,z336,z4,z6]),(0,[z1144,z0,z1,z2,z3,z4]),(0,[z55,z0,z538,z2,z4,z6]),(0,[z8,z0,z1,z2,z1145,z6]),(0,[z1146,z0,z1,z2,z4,z6])],[(0,[z0,z1147,z1,z2,z3,z6]),(0,[z0,z1148,z1,z2,z4,z6])],[(0,[z0,z1,z1149,z2,z4,z6]),(0,[z64,z0,z1,z2,z3,z356])],[(0,[z0,z1150,z1,z2,z3,z6]),(0,[z0,z1,z2,z1145,z4,z6])],[(0,[z213,z245,z79,z3,z4,z6]),(0,[z0,z1,z2,z3,z312,z6]),(0,[z8,z0,z534,z2,z3,z6])],[(0,[z1151,z1,z2,z3,z4,z6]),(0,[z0,z12,z25,z1,z2,z6]),(0,[z0,z12,z1,z2,z6,z187])]],
   [[(0,[z0,z1,z2,z1152,z4,z6]),(0,[z0,z1,z2,z1153,z4,z6]),(0,[z1004,z0,z25,z1,z2,z4])],[(0,[z0,z1,z2,z1154,z4,z6]),(0,[z0,z1,z40,z483,z3,z4]),(0,[z0,z1,z2,z856,z6,z46])],[(0,[z1,z883,z2,z3,z4,z6]),(0,[z0,z1,z1155,z2,z4,z6]),(0,[z56,z69,z2,z58,z4,z6]),(0,[z388,z8,z0,z2,z3,z6]),(0,[z0,z1,z2,z3,z1156,z6]),(0,[z453,z1,z550,z2,z4,z6]),(0,[z8,z0,z17,z25,z2,z6]),(0,[z8,z0,z1,z2,z158,z43])],[(0,[z0,z1,z2,z1157,z4,z6]),(0,[z0,z1,z2,z3,z1158,z6])],[],[(0,[z8,z0,z25,z1,z2,z6]),(0,[z8,z0,z2,z3,z494,z6]),(0,[z8,z0,z1,z2,z6,z187]),(0,[z0,z12,z1,z141,z146,z6]),(0,[z0,z1,z2,z1159,z4,z6]),(0,[z0,z1,z1160,z2,z4,z6])],[(0,[z1,z2,z3,z799,z4,z6]),(0,[z0,z12,z1,z2,z764,z6])],[(0,[z0,z1,z2,z3,z119,z6])],[(0,[z388,z78,z0,z2,z3,z4]),(0,[z0,z1,z2,z1161,z4,z6]),(0,[z319,z1,z2,z167,z3,z6]),(0,[z0,z1,z2,z3,z93,z598]),(0,[z0,z1,z2,z3,z6,z763]),(0,[z60,z0,z2,z77,z4,z284])],[(0,[z210,z0,z25,z2,z4,z6])],[(0,[z0,z2,z117,z47,z3,z6]),(0,[z0,z1,z2,z3,z1162,z6])],[(0,[z55,z0,z1,z2,z294,z6]),(0,[z0,z1,z3,z88,z4,z422])],[(0,[z55,z166,z1,z2,z4,z6]),(0,[z8,z0,z25,z2,z100,z6])],[(0,[z0,z1,z402,z2,z108,z4])],[(0,[z24,z166,z1,z3,z4,z6]),(0,[z55,z137,z0,z1,z88,z4]),(1,[z0,z1,z720,z2,z3])],[(0,[z55,z0,z2,z31,z4,z6]),(0,[z0,z321,z1,z111,z3,z6]),(0,[z14,z0,z1,z2,z4,z324])]],
   [[(0,[z388,z0,z2,z214,z3,z4]),(0,[z8,z0,z72,z25,z2,z6])],[(0,[z0,z1,z1163,z3,z4,z6]),(0,[z0,z1,z1164,z2,z4,z6]),(0,[z0,z2,z228,z31,z6,z46])],[(0,[z8,z213,z1,z79,z3,z6]),(0,[z1165,z0,z1,z2,z4,z6]),(0,[z0,z1,z2,z1166,z3,z6]),(0,[z354,z200,z2,z3,z4,z112])],[(0,[z1,z2,z3,z972,z75,z6]),(0,[z0,z25,z1,z113,z114,z6])],[(0,[z8,z0,z2,z115,z3,z6]),(0,[z0,z1,z2,z3,z1167,z6]),(0,[z55,z0,z321,z1,z2,z6])],[(0,[z0,z1,z2,z1168,z4,z6]),(0,[z0,z1,z2,z1169,z4,z6])],[(0,[z0,z25,z1,z2,z264,z6]),(0,[z8,z0,z25,z2,z70,z6]),(0,[z8,z0,z25,z2,z6,z112]),(0,[z0,z25,z188,z2,z4,z6])],[(0,[z0,z1,z720,z2,z3,z93])],[(0,[z0,z1170,z1,z2,z3,z6]),(0,[z24,z0,z36,z37,z4,z6]),(0,[z24,z0,z108,z37,z3,z4]),(0,[z0,z1,z2,z3,z6,z916]),(0,[z0,z1,z3,z88,z974,z4])],[(0,[z0,z1,z2,z1171,z4,z6]),(0,[z0,z1,z2,z1172,z3,z6]),(0,[z0,z1,z2,z1104,z3,z4])],[],[(0,[z0,z1,z2,z3,z1173,z6]),(0,[z0,z1,z2,z1174,z4,z6]),(0,[z0,z1,z2,z1175,z3,z4]),(0,[z166,z25,z1,z2,z4,z6])],[(0,[z381,z0,z1,z2,z4,z6]),(0,[z55,z0,z1,z111,z4,z6])],[(0,[z883,z26,z2,z3,z4,z6]),(0,[z1176,z0,z1,z2,z4,z6]),(0,[z55,z0,z428,z2,z4,z6]),(0,[z138,z426,z1,z2,z3,z6]),(0,[z0,z1177,z1,z2,z4,z6])],[(0,[z1178,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z1179,z4,z6]),(0,[z106,z0,z25,z1,z13,z6])],[(0,[z106,z0,z1,z333,z3,z6]),(0,[z0,z1,z2,z4,z6,z284]),(0,[z0,z1,z1180,z3,z4,z6]),(0,[z0,z1,z141,z146,z4,z6])]],
   [[(0,[z354,z1,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1181,z6]),(0,[z55,z0,z25,z2,z4,z6]),(0,[z8,z0,z25,z113,z2,z6]),(0,[z354,z1,z3,z473,z4,z6]),(0,[z0,z1182,z1,z2,z4,z6])],[(0,[z1183,z0,z1,z2,z4,z6]),(0,[z1,z2,z3,z4,z1184,z6])],[(0,[z0,z17,z1,z2,z160,z6]),(0,[z0,z25,z1,z473,z4,z6])],[(0,[z14,z0,z1,z4,z718,z6]),(0,[z0,z428,z1,z2,z228,z6])],[(0,[z55,z1,z2,z167,z4,z6]),(0,[z0,z1,z2,z3,z1185,z6])],[(0,[z0,z1,z2,z1186,z4,z6]),(0,[z55,z0,z1,z560,z4,z6]),(1,[z0,z2,z3,z6,z763]),(0,[z60,z0,z1,z111,z3,z4])],[(0,[z1187,z0,z1,z2,z3,z4]),(0,[z0,z1,z1188,z3,z4,z6])],[(0,[z1,z2,z433,z4,z253,z6]),(1,[z0,z428,z2,z228,z6])],[(0,[z0,z1,z2,z3,z1189,z6]),(0,[z0,z1,z424,z2,z93,z116])],[(0,[z0,z1,z2,z608,z4,z6])],[(0,[z0,z1,z2,z3,z1190,z4]),(1,[z0,z2,z733,z4,z6])],[(0,[z34,z1,z2,z221,z4,z6]),(0,[z0,z1,z2,z1191,z4,z6]),(0,[z0,z2,z3,z769,z4,z6])],[(0,[z1,z2,z3,z4,z742,z6]),(0,[z354,z1,z2,z3,z503,z6]),(0,[z0,z140,z1,z720,z2,z3])],[(0,[z8,z0,z12,z25,z2,z6]),(0,[z0,z1,z2,z18,z110,z6]),(0,[z0,z1,z2,z238,z4,z6])],[(0,[z0,z1,z2,z4,z1192,z6]),(0,[z1193,z1,z2,z3,z4,z6])],[]],
   [[(0,[z8,z0,z1,z2,z3,z950])],[(0,[z0,z1,z16,z2,z51,z4])],[(0,[z213,z1,z54,z3,z4,z6]),(0,[z0,z1194,z1,z2,z3,z6]),(0,[z0,z2,z245,z3,z1134,z6]),(0,[z0,z25,z2,z109,z4,z6]),(0,[z0,z25,z2,z4,z6,z888]),(0,[z252,z0,z25,z1,z2,z4]),(0,[z55,z60,z0,z2,z77,z4]),(0,[z55,z0,z1,z169,z4,z6]),(0,[z0,z1,z2,z4,z6,z1195])],[(0,[z0,z1,z2,z214,z3,z4]),(0,[z391,z0,z12,z1,z2,z3]),(0,[z50,z0,z25,z1,z2,z6]),(0,[z0,z1,z2,z3,z1196,z6])],[(0,[z8,z32,z0,z1,z3,z6]),(0,[z0,z25,z309,z2,z4,z6])],[(0,[z1197,z0,z1,z2,z3,z4]),(0,[z0,z1,z2,z10,z4,z6]),(0,[z0,z72,z1,z2,z190,z6])],[(0,[z0,z2,z117,z978,z3,z6]),(0,[z106,z0,z1,z51,z13,z3]),(0,[z76,z0,z140,z1,z2,z3])],[(0,[z8,z340,z0,z1,z2,z6]),(0,[z385,z0,z12,z2,z3,z6])],[(0,[z0,z1,z2,z3,z4,z742]),(0,[z0,z2,z117,z733,z4,z6]),(1,[z0,z2,z3,z769,z4])],[(0,[z0,z1,z3,z1198,z4,z6]),(0,[z24,z0,z402,z37,z4,z6]),(0,[z378,z89,z1,z2,z4,z6]),(0,[z8,z0,z1,z2,z1199,z6]),(0,[z0,z1,z433,z473,z4,z6]),(0,[z0,z1,z1200,z2,z4,z6])],[(0,[z0,z25,z1,z2,z270,z6]),(0,[z8,z0,z25,z2,z37,z6]),(0,[z342,z8,z0,z25,z2,z6]),(0,[z0,z12,z1,z3,z473,z6]),(0,[z1,z2,z1201,z3,z4,z6]),(0,[z0,z1,z2,z4,z614,z43])],[(0,[z8,z56,z69,z2,z3,z6]),(0,[z213,z1,z411,z79,z4,z6])],[(0,[z0,z1,z2,z411,z214,z4])],[(0,[z166,z1,z2,z108,z3,z4]),(0,[z8,z0,z25,z2,z6,z116]),(0,[z0,z1,z2,z3,z1202,z6]),(0,[z0,z12,z1,z2,z6,z868])],[(0,[z0,z1,z2,z433,z4,z6])],[(0,[z1017,z0,z1,z2,z3,z6]),(0,[z0,z201,z25,z2,z4,z6]),(0,[z0,z12,z1,z2,z158,z43]),(0,[z0,z1,z2,z856,z4,z6])]],
   [[(0,[z351,z388,z0,z2,z3,z6]),(0,[z42,z554,z1,z2,z3,z4]),(0,[z24,z166,z2,z3,z4,z6]),(0,[z8,z0,z1,z3,z473,z6]),(0,[z0,z12,z124,z2,z109,z6])],[(0,[z0,z1,z2,z3,z1203,z6]),(0,[z0,z1204,z1,z2,z4,z6]),(0,[z25,z1,z2,z167,z4,z6]),(0,[z0,z12,z1,z2,z136,z6]),(0,[z14,z0,z1,z4,z324,z6]),(0,[z0,z1,z146,z3,z4,z324])],[(0,[z0,z1,z2,z58,z4,z6]),(0,[z398,z0,z1,z260,z3,z4]),(0,[z24,z486,z0,z3,z4,z6]),(0,[z213,z1,z743,z3,z4,z6]),(0,[z0,z25,z20,z2,z4,z6]),(0,[z24,z0,z863,z3,z4,z6]),(0,[z0,z1,z2,z1205,z4,z6]),(0,[z0,z1,z2,z3,z4,z324])],[(0,[z1206,z0,z1,z2,z3,z4]),(0,[z0,z25,z2,z669,z4,z6]),(0,[z22,z1,z2,z666,z3,z4]),(0,[z369,z299,z1,z2,z4,z6])],[(0,[z8,z0,z1,z851,z3,z6]),(0,[z0,z1,z2,z228,z6,z46])],[(0,[z0,z1,z2,z3,z1207,z6]),(0,[z24,z0,z12,z37,z3,z6]),(0,[z0,z1,z2,z263,z4,z6])],[(0,[z0,z1,z2,z1208,z3,z6]),(0,[z24,z391,z0,z37,z3,z4]),(0,[z0,z12,z25,z2,z59,z6]),(0,[z8,z14,z0,z25,z2,z6]),(0,[z55,z0,z1,z2,z503,z6])],[(0,[z8,z0,z25,z2,z88,z6]),(0,[z118,z0,z1,z619,z3,z6]),(0,[z8,z0,z1,z2,z136,z6]),(0,[z0,z1,z2,z902,z3,z4])],[(0,[z703,z1,z2,z35,z4,z6]),(0,[z0,z12,z1,z2,z608,z6]),(0,[z0,z1209,z1,z2,z4,z6]),(0,[z24,z167,z37,z3,z4,z6]),(0,[z55,z106,z0,z1,z13,z6]),(0,[z55,z0,z1,z40,z4,z41])],[(0,[z0,z1,z2,z526,z4,z6]),(0,[z0,z683,z25,z2,z4,z6])],[(0,[z229,z274,z1,z2,z4,z6]),(0,[z55,z8,z0,z25,z2,z6]),(0,[z0,z1,z2,z1210,z4,z6]),(0,[z0,z25,z2,z47,z4,z6]),(0,[z1211,z1,z2,z3,z4,z6]),(0,[z342,z0,z1,z2,z3,z348]),(0,[z0,z1,z2,z433,z503,z6])],[(0,[z0,z1,z2,z3,z4,z1212]),(0,[z0,z140,z1,z2,z186,z3])],[(0,[z0,z1,z3,z1213,z4,z6]),(0,[z1214,z0,z1,z2,z3,z6]),(0,[z230,z8,z0,z25,z2,z6]),(0,[z8,z0,z25,z2,z59,z6]),(0,[z0,z1,z2,z1215,z4,z6]),(0,[z0,z1,z560,z3,z4,z6]),(0,[z0,z1,z2,z3,z4,z1216]),(0,[z0,z1,z3,z974,z4,z41])],[(0,[z55,z351,z0,z1,z2,z6]),(0,[z0,z1,z2,z3,z4,z753]),(0,[z8,z0,z1,z2,z3,z1085]),(0,[z8,z0,z2,z162,z4,z6]),(0,[z0,z1,z2,z185,z6,z46]),(0,[z0,z1,z2,z902,z4,z43])],[(0,[z0,z12,z1,z2,z62,z6]),(0,[z78,z0,z12,z1,z2,z3]),(0,[z0,z2,z1217,z3,z4,z6]),(0,[z8,z0,z1,z2,z608,z6]),(0,[z0,z12,z25,z2,z109,z6])],[(0,[z0,z1,z2,z15,z4,z283])]],
   [[(0,[z0,z1,z2,z3,z1218,z6]),(0,[z0,z1,z2,z4,z6,z344]),(0,[z0,z1,z2,z1219,z4,z6])],[(0,[z0,z1,z2,z62,z270,z6])],[(0,[z0,z1220,z2,z3,z4,z6]),(0,[z1,z2,z3,z4,z1221,z6])],[(0,[z1222,z0,z1,z2,z3,z6]),(0,[z1223,z0,z1,z2,z3,z4]),(0,[z0,z17,z1,z2,z413,z6])],[(0,[z8,z0,z1,z2,z62,z6]),(0,[z0,z2,z245,z1095,z3,z6]),(0,[z0,z1,z40,z281,z3,z4]),(0,[z8,z0,z25,z2,z109,z6]),(0,[z0,z1,z3,z1224,z4,z6]),(0,[z0,z1225,z2,z3,z4,z6]),(0,[z137,z0,z1,z3,z974,z4])],[(0,[z249,z8,z0,z25,z2,z6]),(0,[z55,z0,z1,z2,z258,z6])],[(0,[z0,z27,z1,z2,z3,z6]),(0,[z0,z1,z2,z58,z294,z6]),(0,[z56,z69,z2,z3,z270,z6]),(0,[z0,z1226,z1,z2,z3,z6]),(0,[z60,z0,z25,z2,z77,z4]),(0,[z0,z1,z2,z3,z1227,z6]),(0,[z163,z0,z12,z2,z3,z6]),(0,[z241,z0,z1,z2,z532,z6]),(0,[z0,z1,z2,z125,z6,z46])],[(0,[z0,z1,z1228,z2,z4,z6]),(0,[z55,z67,z1,z2,z75,z6])],[(0,[z0,z1229,z1,z2,z3,z6]),(0,[z0,z1,z2,z1230,z4,z6]),(0,[z8,z0,z2,z3,z123,z6])],[(0,[z8,z0,z670,z2,z3,z6]),(0,[z97,z0,z12,z2,z3,z6])],[(0,[z8,z0,z2,z3,z323,z6])],[(0,[z32,z340,z0,z1,z4,z6]),(0,[z0,z1,z2,z4,z1231,z6]),(0,[z0,z1,z2,z3,z1232,z6])],[(0,[z0,z2,z109,z4,z6,z888]),(0,[z0,z1,z2,z1233,z4,z6]),(0,[z338,z0,z428,z2,z4,z6])],[],[(0,[z0,z1,z2,z3,z1234,z4]),(0,[z0,z1,z2,z3,z4,z1235]),(0,[z0,z1,z2,z1236,z4,z6]),(0,[z106,z8,z0,z25,z2,z6]),(0,[z0,z25,z2,z31,z4,z6]),(0,[z0,z428,z2,z18,z4,z6])],[(0,[z0,z1,z2,z1237,z4,z6]),(0,[z338,z0,z25,z2,z4,z6])]],
   [[(0,[z56,z69,z2,z62,z4,z6]),(0,[z0,z1,z3,z1238,z4,z6])],[(0,[z0,z1239,z1,z2,z3,z6]),(0,[z0,z1,z1240,z2,z3,z6])],[(0,[z56,z2,z261,z3,z4,z6]),(0,[z22,z25,z1,z2,z4,z23])],[(0,[z0,z1,z2,z1241,z3,z6]),(0,[z0,z25,z1,z2,z44,z6]),(0,[z1242,z1,z2,z3,z4,z6])],[(0,[z8,z0,z224,z2,z3,z6]),(0,[z0,z246,z25,z2,z4,z6]),(0,[z0,z1,z2,z1243,z4,z6]),(0,[z1244,z0,z1,z2,z4,z6])],[(0,[z148,z25,z26,z2,z4,z6]),(0,[z32,z0,z1,z3,z4,z6]),(0,[z0,z1245,z1,z2,z4,z6]),(0,[z0,z1,z2,z1051,z4,z6]),(0,[z0,z17,z1,z2,z856,z6])],[(0,[z24,z166,z0,z3,z4,z6]),(0,[z0,z1,z1028,z3,z4,z6])],[(0,[z0,z1,z1246,z3,z4,z6]),(0,[z0,z1,z2,z4,z6,z1247]),(0,[z0,z25,z1,z2,z130,z6]),(0,[z0,z1,z2,z1199,z4,z6])],[(0,[z0,z1,z2,z1248,z4,z6]),(0,[z0,z1,z2,z1249,z4,z6]),(0,[z0,z25,z1,z2,z123,z6]),(0,[z278,z8,z0,z2,z3,z6]),(0,[z0,z1,z113,z3,z114,z6])],[(0,[z1132,z0,z1,z2,z3,z6]),(0,[z0,z1,z2,z195,z250,z6]),(0,[z0,z1,z2,z18,z240,z6]),(0,[z0,z12,z1,z16,z2,z6])],[(0,[z0,z1,z120,z260,z3,z4]),(0,[z0,z1,z2,z3,z6,z1250]),(0,[z8,z0,z2,z3,z336,z6]),(0,[z0,z1,z3,z88,z4,z484]),(0,[z8,z0,z25,z2,z6,z598])],[(0,[z34,z1,z2,z63,z4,z6]),(0,[z1251,z0,z1,z2,z3,z6]),(0,[z0,z1,z158,z169,z4,z43])],[(0,[z0,z1,z2,z3,z972,z6]),(0,[z0,z1,z40,z2,z3,z205]),(0,[z0,z1,z2,z15,z902,z4])],[(0,[z32,z0,z27,z1,z3,z6]),(0,[z0,z1252,z2,z3,z4,z6]),(0,[z0,z1,z2,z3,z1253,z6]),(0,[z0,z239,z1,z2,z4,z304]),(0,[z8,z0,z686,z2,z3,z6])],[(0,[z0,z1,z2,z3,z1254,z6]),(0,[z0,z1,z2,z3,z1255,z6]),(0,[z0,z17,z1,z2,z18,z6]),(0,[z0,z1,z2,z18,z159,z6])],[(0,[z32,z0,z1,z120,z3,z4]),(0,[z8,z0,z1,z16,z2,z6]),(0,[z0,z1,z2,z3,z462,z116])]]]

def SA : ℕ × List W → Bool := fun c => !inB2 8 256 bkA c

def SB : ℕ × List W → Bool := fun c => !inB2 16 512 bkB c

def parents : List (ℕ × List W) := expandN 0 (level0 8 rows)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem gf : allGoalFree 0 (level0 8 rows) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pa0 : chunkB SA 2 ((parents.drop 0).take 1) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem paend : ((parents.drop 1)).isEmpty = true := by
  decide +kernel

theorem windowsA : windowsG (chunkB SA 2) parents 0 [1] = true :=
  windowsG_cons pa0 (windowsG_nil paend)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb0 : chunkB SB 1 ((bkA.flatten.flatten.drop 0).take 506) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb1 : chunkB SB 1 ((bkA.flatten.flatten.drop 506).take 502) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pb2 : chunkB SB 1 ((bkA.flatten.flatten.drop 1008).take 379) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pbend : ((bkA.flatten.flatten.drop 1387)).isEmpty = true := by
  decide +kernel

theorem windowsB : windowsG (chunkB SB 1) bkA.flatten.flatten 0 [506, 502, 379] = true :=
  windowsG_cons pb0 (windowsG_cons pb1 (windowsG_cons pb2 (windowsG_nil pbend)))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc0 : chunkOK 5 ((bkB.flatten.drop 0).take 118).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc1 : chunkOK 5 ((bkB.flatten.drop 118).take 123).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc2 : chunkOK 5 ((bkB.flatten.drop 241).take 121).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc3 : chunkOK 5 ((bkB.flatten.drop 362).take 115).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pc4 : chunkOK 5 ((bkB.flatten.drop 477).take 35).flatten = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pcend : ((bkB.flatten.drop 512)).isEmpty = true := by
  decide +kernel

theorem windowsC : windowsF 5 bkB.flatten 0 [118, 123, 121, 115, 35] = true :=
  windowsF_cons pc0 (windowsF_cons pc1 (windowsF_cons pc2 (windowsF_cons pc3 (windowsF_cons pc4 (windowsF_nil pcend)))))

theorem reject : search 8 rows = false :=
  search_false_C2 (dp := 0) (J := 5) (d := 2) (g1 := 8) (nb1 := 256) (g2 := 16) (nb2 := 512) (by norm_num) gf windowsC windowsB windowsA

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem witness_ok : ∀ x : Fin 6 → Bool, Circuit.eval witness (List.ofFn x) = target x := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sample_ok : ∀ k : Fin 256, target (fun i => (rows.getD i.val 0)[k.val]) = (~~~goal)[k.val] := by
  decide +kernel

theorem solve (s : ℕ) (hs : HasCircuitSize 6 target s) :
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = target x := by
  obtain ⟨C, fits, size, computes⟩ := hs
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, mem, op⟩ := hasNot
    have short : binaryCost C.gates < C.size :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr
        ⟨g, mem, by simp [isBinary, op]⟩
    have bound := bound_from_search rows rfl (by decide) reject sample_ok C.gates C.output fits computes
    refine ⟨witness, by simp [Monotone2, witness], ?_, witness_ok⟩
    change 10 ≤ s
    omega
  · refine ⟨C, ?_, size, computes⟩
    intro g mem
    obtain ⟨op, cap⟩ := fits g mem
    change g.op = .and ∨ g.op = .or ∨ g.op = .not at op
    exact ⟨op.elim Or.inl (fun h => h.elim Or.inr (fun eq => (hasNot ⟨g, mem, eq⟩).elim)), cap⟩

end PEqualNP.Outside.L_meta_93424

theorem PEqualNP.Outside.L_meta_93424 :
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3903383680 * 2 ^ 32 + 3901276160) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3903383680 * 2 ^ 32 + 3901276160) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  exact PEqualNP.Outside.L_meta_93424.solve