import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_136091_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev A := ℕ → Bool
abbrev V := A → Bool
abbrev Basis := V → Prop

def bin (p : Bool → Bool → Bool) (a b : V) : V := fun u => p (a u) (b u)

def ext (S : Basis) (v : V) : Basis := fun w => S w ∨ ∃ h : Bool → Bool, w = h ∘ v

def closed (S : Basis) := ∀ v, S v → ∀ h : Bool → Bool, S (h ∘ v)

theorem closed_ext {S : Basis} (hc : closed S) (v : V) : closed (ext S v) := by
  intro w hw h
  rcases hw with hw | ⟨p, rfl⟩
  · exact Or.inl (hc w hw h)
  · exact Or.inr ⟨h ∘ p, rfl⟩

def can : ℕ → Basis → V → V → Prop
  | 0, S, f, g => S f ∧ S g
  | k+1, S, f, g => (S f ∧ S g) ∨ ∃ a b p, S a ∧ S b ∧ can k (ext S (bin p a b)) f g

theorem can_done {S : Basis} {f g : V} (hf : S f) (hg : S g) (k : ℕ) : can k S f g := by
  cases k with
  | zero => exact ⟨hf,hg⟩
  | succ k => exact Or.inl ⟨hf,hg⟩

theorem can_gate {k : ℕ} {S : Basis} {a b f g : V} (p : Bool → Bool → Bool)
    (ha : S a) (hb : S b) (ht : can k (ext S (bin p a b)) f g) : can (k+1) S f g :=
  Or.inr ⟨a,b,p,ha,hb,ht⟩

theorem can_map {k : ℕ} {S T : Basis} {f g : V} (r : A → A)
    (hm : ∀ v, S v → T (v ∘ r)) (h : can k S f g) : can k T (f ∘ r) (g ∘ r) := by
  induction k generalizing S T with
  | zero => exact ⟨hm f h.1, hm g h.2⟩
  | succ k ih =>
    rcases h with ⟨hf,hg⟩ | ⟨a,b,p,ha,hb,ht⟩
    · exact can_done (hm f hf) (hm g hg) _
    · apply can_gate p (hm a ha) (hm b hb)
      apply ih _ ht
      intro v hv
      rcases hv with hv | ⟨q,rfl⟩
      · exact Or.inl (hm v hv)
      · exact Or.inr ⟨q,rfl⟩

theorem can_congr {k : ℕ} {S : Basis} {f g : V} {u v : A}
    (hs : ∀ a, S a → a u = a v) (h : can k S f g) : f u = f v ∧ g u = g v := by
  induction k generalizing S with
  | zero => exact ⟨hs f h.1,hs g h.2⟩
  | succ k ih =>
    rcases h with ⟨hf,hg⟩ | ⟨a,b,p,ha,hb,ht⟩
    · exact ⟨hs f hf,hs g hg⟩
    · apply ih _ ht
      intro w hw
      rcases hw with hw | ⟨q,rfl⟩
      · exact hs w hw
      · simp only [Function.comp_apply, bin, hs a ha, hs b hb]

def constant (v : V) := ∃ b, ∀ u, v u = b

theorem keep_free {I : Type*} {v : V} {R : Basis} {r : I → A → A}
    (h : R v ∨ ∃ i, constant (v ∘ r i)) (hn : ∀ i, ¬ constant (v ∘ r i)) : R v := by
  rcases h with hs | ⟨i,hi⟩
  · exact hs
  · exact False.elim (hn i hi)

theorem save {I : Type*} {k : ℕ} {S R : Basis} {T : I → Basis} {f g : V}
    (r : I → A → A)
    (hc : ∀ i, closed (T i))
    (hm : ∀ i v, S v → T i (v ∘ r i))
    (hd : ∀ v, S v → R v ∨ ∃ i, constant (v ∘ r i))
    (hf : ∀ i, ¬ constant (f ∘ r i)) (hg : ∀ i, ¬ constant (g ∘ r i))
    (h : can k S f g) :
    can k R f g ∨ ∃ i, 0 < k ∧ can (k-1) (T i) (f ∘ r i) (g ∘ r i) := by
  induction k generalizing S R T with
  | zero => exact Or.inl ⟨keep_free (hd f h.1) hf, keep_free (hd g h.2) hg⟩
  | succ k ih =>
    rcases h with ⟨ha,hb⟩ | ⟨a,b,p,ha,hb,ht⟩
    · exact Or.inl (can_done (keep_free (hd f ha) hf) (keep_free (hd g hb) hg) _)
    · let w := bin p a b
      have skip (i : I) (hw : T i (w ∘ r i)) :
          ∃ j, 0 < k+1 ∧ can (k+1-1) (T j) (f ∘ r j) (g ∘ r j) := by
        refine ⟨i, by omega, can_map (r i) ?_ ht⟩
        intro v hv
        rcases hv with hv | ⟨q,rfl⟩
        · exact hm i v hv
        · exact hc i _ hw q
      rcases hd a ha with haR | ⟨i,c,he⟩
      · rcases hd b hb with hbR | ⟨i,c,he⟩
        · let U := fun i => ext (T i) (w ∘ r i)
          have hm' (i) (v) (hv : ext S w v) : U i (v ∘ r i) := by
            rcases hv with hv | ⟨q,rfl⟩
            · exact Or.inl (hm i v hv)
            · exact Or.inr ⟨q,rfl⟩
          have hd' (v) (hv : ext S w v) : ext R w v ∨ ∃ i, constant (v ∘ r i) := by
            rcases hv with hv | hnew
            · exact (hd v hv).imp_left Or.inl
            · exact Or.inl (Or.inr hnew)
          rcases ih (T := U) (fun i => closed_ext (hc i) _) hm' hd' ht with hR | ⟨i,hk,hi⟩
          · exact Or.inl (can_gate p haR hbR hR)
          · right
            refine ⟨i, by omega, ?_⟩
            have hstep := can_gate p (hm i a ha) (hm i b hb) hi
            convert hstep using 1; omega
        · right
          apply skip i
          have eq : w ∘ r i = (fun z => p z c) ∘ (a ∘ r i) := by
            funext u
            change p _ ((b ∘ r i) u) = _
            rw [he]
            rfl
          rw [eq]
          exact hc i _ (hm i a ha) _
      · right
        apply skip i
        have eq : w ∘ r i = (fun z => p c z) ∘ (b ∘ r i) := by
          funext u
          change p ((a ∘ r i) u) _ = _
          rw [he]
          rfl
        rw [eq]
        exact hc i _ (hm i b hb) _

def atoms (P : ℕ → Prop) : Basis := fun v =>
  constant v ∨ ∃ i, P i ∧ ∃ h : Bool → Bool, v = fun u => h (u i)

theorem atoms_closed (P : ℕ → Prop) : closed (atoms P) := by
  rintro v (⟨c,hc⟩ | ⟨i,hi,p,rfl⟩) h
  · exact Or.inl ⟨h c,fun u => congrArg h (hc u)⟩
  · exact Or.inr ⟨i,hi,h ∘ p,rfl⟩

theorem atoms_congr {P : ℕ → Prop} {u v : A} (h : ∀ i, P i → u i = v i) :
    ∀ w, atoms P w → w u = w v := by
  rintro w (⟨c,hc⟩ | ⟨i,hi,p,rfl⟩)
  · rw [hc,hc]
  · exact congrArg p (h i hi)

def col (i : ℕ) : Bool := decide (i % 2 = 1)

def pr : ℕ → Bool → V
  | 0, d => fun _ => d
  | n+1, d => fun u => if u n then col n else pr n d u

def pt (s : Finset ℕ) : A := fun i => decide (i ∈ s)

theorem pr_miss (n : ℕ) (d : Bool) (u : A) (h : ∀ i < n, u i = false) : pr n d u = d := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [pr,h n (by omega)] using ih (fun i hi => h i (by omega))

theorem pr_hit {n i : ℕ} (d : Bool) (u : A) (hi : i < n) (he : u i = true)
    (ht : ∀ j < n, i < j → u j = false) : pr n d u = col i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i = n
    · subst i
      simp [pr,he]
    · simpa [pr,ht n (by omega) (by omega)] using ih (by omega) (fun j hj => ht j (by omega))

theorem pr_empty (n : ℕ) (d : Bool) : pr n d (pt ∅) = d :=
  pr_miss _ _ _ (by simp [pt])

theorem pr_single {n i : ℕ} (h : i < n) (d : Bool) : pr n d (pt {i}) = col i :=
  pr_hit d _ h (by simp [pt]) (by intro j hj hij; simp [pt, show j ≠ i by omega])

theorem pr_double {n i j : ℕ} (hi : i < j) (hj : j < n) (d : Bool) :
    pr n d (pt {i,j}) = col j :=
  pr_hit d _ hj (by simp [pt]) (by
    intro k hk hjk
    simp [pt, show k ≠ i by omega, show k ≠ j by omega])

theorem flip_col (i : ℕ) : col (i+1) = !(col i) := by
  by_cases e : i % 2 = 1
  · simp [col, e, show (i+1) % 2 ≠ 1 by omega]
  · simp [col, e, show (i+1) % 2 = 1 by omega]

def separate (n i j : ℕ) (p : Bool → Bool → Bool) : Basis :=
  ext (atoms (fun k => k < n ∧ k ≠ i ∧ k ≠ j)) (fun u => p (u i) (u j))

theorem bad_pair_ordered {n i j k : ℕ} (hij : i < j) (hjn : j < n) (p : Bool → Bool → Bool)
    (h : can k (separate n i j p) (pr n true) (pr n false)) : False := by
  have hne : i ≠ j := by omega
  have hni : j ≠ i := by omega
  have agree (s t : Finset ℕ)
      (hs : ∀ a, a ≠ i → a ≠ j → (a ∈ s ↔ a ∈ t))
      (hp : p (pt s i) (pt s j) = p (pt t i) (pt t j)) :
      pr n true (pt s) = pr n true (pt t) ∧ pr n false (pt s) = pr n false (pt t) := by
    apply can_congr _ h
    rintro v (hv | ⟨q,rfl⟩)
    · apply atoms_congr _ v hv
      intro a ha
      simp only [pt,decide_eq_decide]
      exact hs a ha.2.1 ha.2.2
    · exact congrArg q hp
  have hi0 : p false false ≠ p true false := by
    intro he
    have hh := agree ∅ {i} (by intro a hai haj; simp [hai]) (by simpa [pt,hne,hni] using he)
    rw [pr_empty,pr_empty,pr_single (by omega),pr_single (by omega)] at hh
    simp_all
  have hj0 : p false false ≠ p false true := by
    intro he
    have hh := agree ∅ {j} (by intro a hai haj; simp [haj]) (by simpa [pt,hne,hni] using he)
    rw [pr_empty,pr_empty,pr_single hjn,pr_single hjn] at hh
    simp_all
  have he : p true false = p false true := by
    exact (show ∀ x y z : Bool, x ≠ y → x ≠ z → y = z by decide) _ _ _ hi0 hj0
  have hh := agree {i} {j} (by intro a hai haj; simp [hai,haj]) (by simpa [pt,hne,hni] using he)
  have hc : col i = col j := by simpa [pr_single (i := i) (by omega : i < n), pr_single hjn] using hh.1
  have hgap : i+1 < j := by
    by_contra hn
    have eq : j = i+1 := by omega
    rw [eq, flip_col] at hc
    cases e : col i <;> simp_all
  have hmid : i+1 ≠ j := by omega
  have hjmid : j ≠ i+1 := by omega
  have hh' := agree {i,i+1} {i+1,j} (by intro a hai haj; simp [hai,haj]) (by
    simpa [pt,hne,hni,hmid,hjmid] using he)
  rw [pr_double (by omega : i < i+1) (by omega),pr_double hgap hjn,flip_col,← hc] at hh'
  cases e : col i <;> simp_all

theorem bad_pair {n i j k : ℕ} (hin : i < n) (hjn : j < n) (hne : i ≠ j)
    (p : Bool → Bool → Bool) : ¬ can k (separate n i j p) (pr n true) (pr n false) := by
  intro h
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact bad_pair_ordered hij hjn p h
  · apply bad_pair_ordered (k := k) hji hin (fun a b => p b a)
    apply can_map (id : A → A) _ h
    rintro v ((hv | ⟨t,ht,q,rfl⟩) | ⟨q,rfl⟩)
    · exact Or.inl (Or.inl hv)
    · exact Or.inl (Or.inr ⟨t,⟨ht.1,ht.2.2,ht.2.1⟩,q,rfl⟩)
    · exact Or.inr ⟨q,rfl⟩

def raw (n : ℕ) := atoms (fun i => i < n)

theorem pr_not_raw {n : ℕ} (hn : 2 ≤ n) : ¬ raw n (pr n true) := by
  intro hv
  have h0 : pr n true (pt ∅) ≠ pr n true (pt {0}) := by
    rw [pr_empty, pr_single (by omega)]
    decide
  have h1 : pr n true (pt {0}) ≠ pr n true (pt {0,1}) := by
    rw [pr_single (by omega),pr_double (by decide) (by omega)]
    decide
  rcases hv with ⟨c,hc⟩ | ⟨i,hi,p,he⟩
  · exact h0 ((hc _).trans (hc _).symm)
  · rw [he] at h0 h1
    by_cases e : i = 0
    · simp [pt,e] at h1
    · simp [pt,e] at h0

theorem first_gate {k n : ℕ} {f g : V} (hn : ¬ raw n f)
    (h : can k (raw n) f g) :
    ∃ (t i j : ℕ) (p : Bool → Bool → Bool), t+1 ≤ k ∧ i < n ∧ j < n ∧ i ≠ j ∧
      can t (ext (raw n) (fun u => p (u i) (u j))) f g := by
  induction k with
  | zero => exact False.elim (hn h.1)
  | succ k ih =>
    rcases h with ⟨ha,-⟩ | ⟨a,b,p,ha,hb,ht⟩
    · exact False.elim (hn ha)
    · by_cases hw : raw n (bin p a b)
      · have h' : can k (raw n) f g := by
          apply can_map (id : A → A) _ ht
          rintro v (hv | ⟨q,rfl⟩)
          · exact hv
          · exact atoms_closed _ _ hw q
        obtain ⟨t,i,j,q,hs,hi,hj,hne,ht'⟩ := ih h'
        exact ⟨t,i,j,q,by omega,hi,hj,hne,ht'⟩
      · rcases ha with ⟨c,he⟩ | ⟨i,hi,l,rfl⟩
        · exfalso
          apply hw
          have eq : bin p a b = (fun z => p c z) ∘ b := by funext u; simp [bin,he]
          rw [eq]
          exact atoms_closed _ _ hb _
        · rcases hb with ⟨c,he⟩ | ⟨j,hj,r,rfl⟩
          · exfalso
            apply hw
            exact Or.inr ⟨i,hi,fun z => p (l z) c, by funext u; simp [bin,he]⟩
          · by_cases e : i = j
            · subst j
              exact False.elim (hw (Or.inr ⟨i,hi,fun z => p (l z) (r z),rfl⟩))
            · exact ⟨k,i,j,fun x y => p (l x) (r y),by omega,hi,hj,e,ht⟩

def off (i : ℕ) (u : A) : A := fun j => if j = i then false else u j

theorem off_empty (i : ℕ) : off i (pt ∅) = pt ∅ := by
  funext j
  simp [off,pt]

theorem off_single {i j : ℕ} (hne : j ≠ i) : off i (pt {j}) = pt {j} := by
  funext t
  by_cases e : t = i
  · subst t
    simp [off,pt,Ne.symm hne]
  · simp [off,e]

theorem not_const_of_points {v : V} {u w : A} (h : v u ≠ v w) : ¬ constant v :=
  fun ⟨_,hc⟩ => h ((hc u).trans (hc w).symm)

theorem survive_off {n : ℕ} (hn : 4 ≤ n) (i : ℕ) (d : Bool) :
    ¬ constant (pr n d ∘ off i) := by
  obtain ⟨j,hj,hne,hd⟩ : ∃ j, j < n ∧ j ≠ i ∧ col j ≠ d := by
    cases d with
    | false =>
      by_cases e : i = 1
      · exact ⟨3,by omega,by omega,by decide⟩
      · exact ⟨1,by omega,Ne.symm e,by decide⟩
    | true =>
      by_cases e : i = 0
      · exact ⟨2,by omega,by omega,by decide⟩
      · exact ⟨0,by omega,Ne.symm e,by decide⟩
  apply not_const_of_points (u := pt {j}) (w := pt ∅)
  simpa only [Function.comp_apply,off_single hne,off_empty,pr_single hj,pr_empty] using hd

theorem atoms_off {n i : ℕ} {v : V} (hv : raw n v) : raw n (v ∘ off i) := by
  rcases hv with ⟨c,he⟩ | ⟨j,hj,p,rfl⟩
  · exact Or.inl ⟨c,fun u => he _⟩
  · by_cases e : j = i
    · exact Or.inl ⟨p false,by simp [off,e]⟩
    · exact Or.inr ⟨j,hj,p,by simp [Function.comp_def,off,e]⟩

theorem can_mono {d e : ℕ} (he : d ≤ e) {B : Basis} {f g : V} (hcan : can d B f g) :
    can e B f g := by
  induction d generalizing e B with
  | zero => exact can_done hcan.1 hcan.2 _
  | succ d ih =>
    obtain ⟨e,rfl⟩ : ∃ e', e = e'+1 := ⟨e-1,by omega⟩
    rcases hcan with ⟨hf,hg⟩ | ⟨a,b,q,ha,hb,hrest⟩
    · exact can_done hf hg _
    · exact can_gate q ha hb (ih (by omega) hrest)

theorem first_saving {n k : ℕ} (hn : 4 ≤ n) (h : can k (raw n) (pr n true) (pr n false)) :
    ∃ i, i < n ∧ 2 ≤ k ∧ can (k-2) (raw n) (pr n true ∘ off i) (pr n false ∘ off i) := by
  obtain ⟨t,i,j,p,hk,hi,hj,hne,ht⟩ := first_gate (pr_not_raw (by omega)) h
  let ix (b : Bool) := if b then i else j
  let w : V := fun u => p (u i) (u j)
  have hw (b : Bool) : raw n (w ∘ off (ix b)) := by
    cases b with
    | false => exact Or.inr ⟨i,hi,fun z => p z false,by simp [w,ix,Function.comp_def,off,hne]⟩
    | true => exact Or.inr ⟨j,hj,fun z => p false z,by simp [w,ix,Function.comp_def,off,Ne.symm hne]⟩
  have hm (b : Bool) (v : V) (hv : ext (raw n) w v) : raw n (v ∘ off (ix b)) := by
    rcases hv with hv | ⟨q,rfl⟩
    · exact atoms_off hv
    · exact atoms_closed _ _ (hw b) q
  have hd (v : V) (hv : ext (raw n) w v) :
      separate n i j p v ∨ ∃ b : Bool, constant (v ∘ off (ix b)) := by
    rcases hv with (hc | ⟨l,hl,q,rfl⟩) | hnew
    · exact Or.inl (Or.inl (Or.inl hc))
    · by_cases ei : l = i
      · exact Or.inr ⟨true,q false,by simp [ix,off,ei]⟩
      by_cases ej : l = j
      · exact Or.inr ⟨false,q false,by simp [ix,off,ej]⟩
      exact Or.inl (Or.inl (Or.inr ⟨l,⟨hl,ei,ej⟩,q,rfl⟩))
    · exact Or.inl (Or.inr hnew)
  rcases save (fun b => off (ix b)) (fun _ => atoms_closed _) hm hd
      (fun b => survive_off hn (ix b) true) (fun b => survive_off hn (ix b) false) ht with
    hr | ⟨b,hpos,hs⟩
  · exact False.elim (bad_pair hi hj hne p hr)
  · refine ⟨ix b,by cases b <;> simp [ix,hi,hj], by omega, ?_⟩
    exact can_mono (by omega) hs

theorem save_one {k : ℕ} {S R T : Basis} {f g : V} (r : A → A)
    (hc : closed T) (hm : ∀ v, S v → T (v ∘ r))
    (hd : ∀ v, S v → R v ∨ constant (v ∘ r))
    (hf : ¬ constant (f ∘ r)) (hg : ¬ constant (g ∘ r))
    (h : can k S f g) (hr : ¬ can k R f g) :
    0 < k ∧ can (k-1) T (f ∘ r) (g ∘ r) := by
  rcases save (I := Unit) (fun _ => r) (fun _ => hc) (fun _ => hm)
      (fun v hv => (hd v hv).imp_right (fun e => ⟨(),e⟩)) (fun _ => hf) (fun _ => hg) h with
    hbad | ⟨_,hs⟩
  · exact False.elim (hr hbad)
  · exact hs

def gap (s : ℕ) (u : A) : A := fun t =>
  if t < s then u t else if t < s+2 then false else u (t-2)

theorem pr_congr {n : ℕ} {u v : A} (d : Bool) (h : ∀ t < n, u t = v t) : pr n d u = pr n d v := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pr,h n (by omega),ih (fun t ht => h t (by omega))]

theorem pr_gap (s l : ℕ) (d : Bool) (u : A) :
    pr (s+l+2) d (gap s u) = pr (s+l) d u := by
  induction l with
  | zero =>
    simp only [Nat.add_zero, pr, gap, show ¬s+1 < s by omega, show s+1 < s+2 by omega,
      lt_irrefl, show s < s+2 by omega, ↓reduceIte, Bool.false_eq_true]
    apply pr_congr
    intro t ht
    simp [gap,ht]
  | succ l ih =>
    change (if gap s u (s+l+2) then col (s+l+2) else pr (s+l+2) d (gap s u)) = _
    rw [ih]
    change _ = (if u (s+l) then col (s+l) else pr (s+l) d u)
    simp [gap,col, show ¬ s+l+2 < s by omega, Nat.add_mod]

theorem gap_chain {s n : ℕ} (hs : s ≤ n) (d : Bool) (u : A) :
    pr (n+2) d (gap s u) = pr n d u := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hs
  exact pr_gap s l d u

theorem gap_reset {s i : ℕ} (hl : s ≤ i) (hr : i < s+2) (u : A) :
    off i (gap s u) = gap s u := by
  funext t
  by_cases e : t = i
  · subst t
    simp [off,gap,show ¬i < s by omega,hr]
  · simp [off,e]

theorem pr_nonconst {n : ℕ} (hn : 2 ≤ n) (d : Bool) : ¬ constant (pr n d) := by
  cases d with
  | true =>
    apply not_const_of_points (u := pt ∅) (w := pt {0})
    rw [pr_empty,pr_single (by omega)]
    decide
  | false =>
    apply not_const_of_points (u := pt ∅) (w := pt {1})
    rw [pr_empty,pr_single (by omega)]
    decide

theorem second_saving {n k i : ℕ} (hn : 2 ≤ n) (hev : n % 2 = 0) (hi : i < n+2)
    (h : can k (raw (n+2)) (pr (n+2) true ∘ off i) (pr (n+2) false ∘ off i)) :
    0 < k ∧ can (k-1) (raw n) (pr n true) (pr n false) := by
  let s := 2 * (i / 2)
  let j := if i = s then s+1 else s
  have hs : s ≤ n := by dsimp [s]; omega
  have hil : s ≤ i := by dsimp [s]; omega
  have hir : i < s+2 := by dsimp [s]; omega
  have hjl : s ≤ j := by dsimp [j]; split <;> omega
  have hjr : j < s+2 := by dsimp [j]; split <;> omega
  have hji : j ≠ i := by dsimp [j]; split <;> omega
  let R := atoms (fun t => t < n+2 ∧ t ≠ j)
  have eq (d : Bool) : (pr (n+2) d ∘ off i) ∘ gap s = pr n d := by
    funext u
    exact (congrArg (pr (n+2) d) (gap_reset hil hir u)).trans (gap_chain hs d u)
  have hm (v : V) (hv : raw (n+2) v) : raw n (v ∘ gap s) := by
    rcases hv with ⟨c,he⟩ | ⟨t,ht,p,rfl⟩
    · exact Or.inl ⟨c,fun u => he _⟩
    · by_cases ea : t < s
      · exact Or.inr ⟨t,by omega,p,by simp [Function.comp_def,gap,ea]⟩
      by_cases eb : t < s+2
      · exact Or.inl ⟨p false,by simp [gap,ea,eb]⟩
      exact Or.inr ⟨t-2,by omega,p,by simp [Function.comp_def,gap,ea,eb]⟩
  have hd (v : V) (hv : raw (n+2) v) : R v ∨ constant (v ∘ gap s) := by
    rcases hv with hv | ⟨t,ht,p,rfl⟩
    · exact Or.inl (Or.inl hv)
    · by_cases e : t = j
      · subst t
        exact Or.inr ⟨p false,by simp [gap,show ¬j < s by omega,hjr]⟩
      · exact Or.inl (Or.inr ⟨t,⟨ht,e⟩,p,rfl⟩)
  have hr : ¬ can k R (pr (n+2) true ∘ off i) (pr (n+2) false ∘ off i) := by
    intro hc
    have hag : ∀ v, R v → v (pt ∅) = v (pt {j}) := by
      apply atoms_congr
      intro t ht
      simp [pt,ht.2]
    have hh := can_congr hag hc
    simp only [Function.comp_apply,off_empty,off_single hji,pr_empty,pr_single (by omega : j < n+2)] at hh
    simp_all
  have hstep := save_one (gap s) (atoms_closed _) hm hd
    (by rw [eq]; exact pr_nonconst hn true) (by rw [eq]; exact pr_nonconst hn false) h hr
  simpa only [eq, raw] using hstep

theorem alternating_lower (m : ℕ) (hm : 1 ≤ m) (k : ℕ)
    (h : can k (raw (2*m)) (pr (2*m) true) (pr (2*m) false)) : 3*m ≤ k+2 := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    by_cases e : m = 0
    · subst m
      obtain ⟨t,i,j,p,ht,-⟩ := first_gate (pr_not_raw (by decide)) h
      omega
    · obtain ⟨i,hi,hk,hs⟩ := first_saving (by omega) h
      obtain ⟨hk',hs'⟩ := second_saving (n := 2*m) (by omega) (by omega) (by omega : i < 2*m+2) hs
      have := ih (by omega) _ hs'
      omega

def orig (n : ℕ) : V := fun u => pr n (!(u n)) u

theorem pr_off_end (n : ℕ) (d : Bool) (u : A) : pr n d (off n u) = pr n d u :=
  pr_congr d (fun t ht => by simp [off,show t ≠ n by omega])

theorem orig_lower (m k : ℕ) (hm : 1 ≤ m)
    (h : can k (raw (2*m+1)) (orig (2*m)) (pr (2*m) false)) : 3*m-1 ≤ k := by
  let n := 2*m
  have hn : 2 ≤ n := by dsimp [n]; omega
  have hF : orig n ∘ off n = pr n true := by
    funext u
    change pr n (!(off n u n)) (off n u) = pr n true u
    rw [show off n u n = false by simp [off]]
    exact pr_off_end n true u
  have hG : pr n false ∘ off n = pr n false := funext (pr_off_end n false)
  have hm' (v : V) (hv : raw (n+1) v) : raw n (v ∘ off n) := by
    rcases hv with ⟨c,he⟩ | ⟨t,ht,p,rfl⟩
    · exact Or.inl ⟨c,fun u => he _⟩
    · by_cases e : t = n
      · exact Or.inl ⟨p false,by simp [off,e]⟩
      · exact Or.inr ⟨t,by omega,p,by simp [Function.comp_def,off,e]⟩
  have hd (v : V) (hv : raw (n+1) v) : raw n v ∨ constant (v ∘ off n) := by
    rcases hv with hv | ⟨t,ht,p,rfl⟩
    · exact Or.inl (Or.inl hv)
    · by_cases e : t = n
      · exact Or.inr ⟨p false,by simp [off,e]⟩
      · exact Or.inl (Or.inr ⟨t,by omega,p,rfl⟩)
  have hr : ¬ can k (raw n) (orig n) (pr n false) := by
    intro hc
    have hag : ∀ v, raw n v → v (pt ∅) = v (pt {n}) :=
      atoms_congr (fun t (ht : t < n) => by simp [pt,show t ≠ n by omega])
    have hh := (can_congr hag hc).1
    have hmiss (d : Bool) : pr n d (pt {n}) = d :=
      pr_miss _ _ _ (fun t ht => by simp [pt,show t ≠ n by omega])
    simp [orig,pr_empty,hmiss,pt] at hh
  obtain ⟨hk,hs⟩ := save_one (off n) (atoms_closed _) hm' hd
    (by rw [hF]; exact pr_nonconst hn true) (by rw [hG]; exact pr_nonconst hn false) h hr
  rw [hF,hG] at hs
  have := alternating_lower m hm (k-1) hs
  omega

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

theorem getD_snoc {α : Type*} (l : List α) (v d : α) (i : ℕ) :
    (l ++ [v]).getD i d = if i = l.length then v else l.getD i d := by
  by_cases h : i = l.length
  · subst i; simp
  · by_cases hlt : i < l.length
    · rw [ite_eq_right h, List.getD_append _ _ _ _ hlt]
    · simp [h,List.getD_eq_getElem?_getD,List.getElem?_eq_none (show l.length ≤ i by omega),
        List.getElem?_eq_none (show (l++[v]).length ≤ i by simp; omega)]

theorem gate_bin (W : A → List Bool) (S : Basis) (hs : ∀ i, S (fun u => (W u).getD i false))
    (g : Gate) (hg : g.inputs.length ≤ 2) :
    ∃ a b p, S a ∧ S b ∧ (fun u => g.op.eval (g.inputs.map fun i => (W u).getD i false)) = bin p a b := by
  cases g with
  | mk op ins =>
    cases ins with
    | nil => exact ⟨_,_,fun _ _ => op.eval [],hs 0,hs 0,rfl⟩
    | cons i tail =>
      cases tail with
      | nil => exact ⟨_,_,fun x _ => op.eval [x],hs i,hs i,rfl⟩
      | cons j rest =>
        obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by simpa using hg)
        exact ⟨_,_,fun x y => op.eval [x,y],hs i,hs j,rfl⟩

theorem simulate (gs : List Gate) (p q : ℕ) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2)
    (W : A → List Bool) (n : ℕ) (hlen : ∀ u, (W u).length = n)
    (S : Basis) (hs : ∀ i, S (fun u => (W u).getD i false)) :
    can gs.length S (fun u => (gs.foldl step (W u)).getD p false)
      (fun u => (gs.foldl step (W u)).getD q false) := by
  induction gs generalizing n W S with
  | nil => exact ⟨hs p,hs q⟩
  | cons g gs ih =>
    obtain ⟨a,b,op,ha,hb,he⟩ := gate_bin W S hs g (hg g (by simp))
    apply can_gate op ha hb
    apply ih (fun g' hg' => hg g' (by simp [hg'])) (fun u => step (W u) g) (n+1)
      (by intro u; simp [step,hlen])
    intro i
    by_cases e : i = n
    · right
      refine ⟨id, ?_⟩
      funext u
      simpa [step,getD_snoc,hlen,e] using congrFun he u
    · left
      simpa only [step,getD_snoc,hlen,e,↓reduceIte] using hs i

def input (m : ℕ) (u : A) (i : Fin (2*m+1)) : Bool :=
  if i.val = 0 then !(u (2*m)) else if i.val % 2 = 1 then u i.val else !(u (i.val-2))

def dataList (m : ℕ) (u : A) := List.ofFn (input m u)

theorem lookup (m i : ℕ) (u : A) : (dataList m u).getD i false =
    if hi : i < 2*m+1 then input m u ⟨i,hi⟩ else false := by
  simp only [dataList,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  split_ifs <;> rfl

theorem data_raw (m i : ℕ) : raw (2*m+1) (fun u => (dataList m u).getD i false) := by
  by_cases hi : i < 2*m+1
  · by_cases he : i = 0
    · exact Or.inr ⟨2*m,by omega,Bool.not,by funext u; rw [lookup]; simp [input,he]⟩
    by_cases ho : i % 2 = 1
    · exact Or.inr ⟨i,hi,id,by funext u; rw [lookup]; simp [hi,input,he,ho]⟩
    · exact Or.inr ⟨i-2,by omega,Bool.not,by funext u; rw [lookup]; simp [hi,input,he,ho]⟩
  · exact Or.inl ⟨false,by intro u; simp only [lookup,hi,↓reduceDIte]⟩

def foldChain (m : ℕ) (l : List Bool) (d : Bool) :=
  (List.range m).foldl (fun acc j => l.getD (2*j+1) false || (l.getD (2*j+2) false && acc)) d

theorem fold_succ (m : ℕ) (l : List Bool) (d : Bool) : foldChain (m+1) l d =
    (l.getD (2*m+1) false || (l.getD (2*m+2) false && foldChain m l d)) := by
  simp [foldChain,List.range_succ,List.foldl_append]

theorem fold_data (m k : ℕ) (hk : k ≤ m) (d : Bool) (u : A) :
    foldChain k (dataList m u) d = pr (2*k) d u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fold_succ,ih (by omega)]
    have ha : (dataList m u).getD (2*k+1) false = u (2*k+1) := by
      rw [lookup]
      simp [show 2*k+1 < 2*m+1 by omega, input, show (2*k+1) % 2 = 1 by omega]
    have hb : (dataList m u).getD (2*k+2) false = !(u (2*k)) := by
      rw [lookup]
      simp [show 2*k+2 < 2*m+1 by omega, input]
    rw [ha,hb,show 2*(k+1) = 2*k+2 by omega]
    simp only [pr,col, show (2*k+1) % 2 = 1 by omega, show (2*k) % 2 ≠ 1 by omega,
      decide_true,decide_false]
    cases u (2*k+1) <;> cases u (2*k) <;> simp

theorem fold_set (m : ℕ) (l : List Bool) (d : Bool) : foldChain m (l.set 0 false) d = foldChain m l d := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [fold_succ,fold_succ,ih]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_set_ne (by omega : 0 ≠ 2*m+1),
      List.getElem?_set_ne (by omega : 0 ≠ 2*m+2)]

theorem set_zero (l : List Bool) : (l.set 0 false).getD 0 false = false := by
  cases l <;> simp

theorem lower_bound (m : ℕ) (hm : 1 ≤ m) (C : Circuit) (o : ℕ)
    (hfan : FanInTwo C)
    (hF : ∀ x : Fin (2*m+1) → Bool, C.eval (List.ofFn x) =
      foldChain m (List.ofFn x) ((List.ofFn x).getD 0 false))
    (hG : ∀ x : Fin (2*m+1) → Bool, (C.wires (List.ofFn x)).getD o false =
      foldChain m ((List.ofFn x).set 0 false) (((List.ofFn x).set 0 false).getD 0 false)) :
    3*m-1 ≤ C.size := by
  have h := simulate C.gates C.output o (fun g hg => (hfan g hg).2) (dataList m) (2*m+1)
    (by simp [dataList]) (raw (2*m+1)) (data_raw m)
  change can C.size _ (fun u => C.eval (dataList m u)) (fun u => (C.wires (dataList m u)).getD o false) at h
  apply orig_lower m C.size hm
  have he (u : A) : C.eval (dataList m u) = orig (2*m) u := by
    have hh := hF (input m u)
    change C.eval (dataList m u) = foldChain m (dataList m u) ((dataList m u).getD 0 false) at hh
    rw [hh,fold_data m m le_rfl]
    rw [lookup]
    simp [input,orig]
  have hz (u : A) : (C.wires (dataList m u)).getD o false = pr (2*m) false u := by
    have hh := hG (input m u)
    change (C.wires (dataList m u)).getD o false =
      foldChain m ((dataList m u).set 0 false) (((dataList m u).set 0 false).getD 0 false) at hh
    rw [hh,set_zero,fold_set,fold_data m m le_rfl]
  simpa only [he,hz] using h

end PEqualNP.Outside.L_meta_136091_aux

theorem PEqualNP.Outside.L_meta_136091 :
∀ m : ℕ, 1 ≤ m → let F : List Bool → Bool := fun l => (List.range m).foldl (fun acc j => l.getD (2 * j + 1) false || (l.getD (2 * j + 2) false && acc)) (l.getD 0 false); ∀ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ), PEqualNP.MetaComplexity.FanInTwo C → (∀ x : Fin (2 * m + 1) → Bool, C.eval (List.ofFn x) = F (List.ofFn x)) → o < 2 * m + 1 + C.size → (∀ x : Fin (2 * m + 1) → Bool, (C.wires (List.ofFn x)).getD o false = F ((List.ofFn x).set 0 false)) → 3 * m - 1 ≤ C.size := by
  intro m hm F C o hfan hF _ hG
  exact PEqualNP.Outside.L_meta_136091_aux.lower_bound m hm C o hfan hF hG
