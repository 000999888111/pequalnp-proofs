import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_81103_aux

namespace MonoFront64141

abbrev W := BitVec 25
abbrev Row := Fin 25
abbrev Wire := Row → Bool
def obs (w : W) : Wire := fun r => w.getLsbD r.val
def word (op : Bool) (a b : W) := if op then a ||| b else a &&& b
def meetW (op : Bool) (a b : Wire) : Wire := if op then fun r => a r || b r else fun r => a r && b r
def better (T a z : W) : Bool :=
  ((z &&& ~~~a &&& T) == 0) && ((a &&& ~~~z &&& ~~~T) == 0)
def Toward (T a b : Wire) := ∀ r, a r=T r → b r=T r
theorem toward_refl (T a : Wire) : Toward T a a := fun _ h => h
theorem toward_trans {T a b c} (h : Toward T a b) (g : Toward T b c) : Toward T a c := fun i e => g i (h i e)
theorem toward_comb {T a b c d} (e : Toward T a c) (f : Toward T b d) (o : Bool) :
    Toward T (meetW o a b) (meetW o c d) := by
  intro r hold
  have es:=e r; have fs:=f r
  cases o <;> cases va : a r <;> cases vb : b r <;> cases vc : c r <;> cases vd : d r <;> cases vt : T r <;> simp_all [meetW]
theorem obs_word (o : Bool) (a b : W) : obs (word o a b)=meetW o (obs a) (obs b) := by
  funext r; cases o <;> simp [word,obs,meetW]
theorem better_sound {T a z : W} (h : better T a z=true) : Toward (obs T) (obs z) (obs a) := by
  simp [better] at h
  intro r h0
  have h1 := congrArg (fun v : W => v.getLsbD r.val) h.1
  have h2 := congrArg (fun v : W => v.getLsbD r.val) h.2
  simp [obs,BitVec.getLsbD_not, r.isLt] at h1 h2 h0 ⊢
  cases ha : a[r.val] <;> cases hz : z[r.val] <;> cases ht : T[r.val] <;> simp_all
theorem obs_inj {a b : W} (h : obs a=obs b) : a=b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact congrFun h ⟨i,hi⟩
theorem better_self (T w : W) : better T w w=true := by simp [better,BitVec.and_assoc,BitVec.and_not_self]

def stock (roots av : Finset W) : Finset W := insert 0 (insert (BitVec.allOnes 25) (roots ∪ av))
def Fresh (T : W) (roots av : Finset W) (z : W) := ∀ x∈stock roots av, better T x z=false
theorem fresh_mono {T roots av bv z} (h : Fresh T roots av z) (sub : bv⊆av) : Fresh T roots bv z := by
  intro x hx
  apply h x
  simp only [stock,Finset.mem_insert,Finset.mem_union] at hx ⊢
  exact hx.imp_right (fun v => v.imp_right (fun w => w.imp_right (fun m => sub m)))

inductive Front (T : W) (roots : Finset W) : Nat → Finset W → Prop
  | start : Front T roots 0 roots
  | add {p av a b o} (prev : Front T roots p av) (ha : a∈av) (hb : b∈av) (ne : a≠b)
      (fresh : Fresh T roots av (word o a b)) : Front T roots (p+1) (insert (word o a b) av)

theorem front_root {T roots p av} (f : Front T roots p av) : roots⊆av := by
  induction f with
  | start => exact fun _ h => h
  | add _ _ _ _ _ ih => exact fun _ h => Finset.mem_insert_of_mem (ih h)

inductive Live (T : W) (roots : Finset W) : Nat → Finset W → Prop
  | done : Live T roots 0 {T}
  | join {s rest a b o} (ne : a≠b) (fresh : Fresh T roots (insert a (insert b rest)) (word o a b))
      (tail : Live T roots s (insert (word o a b) rest)) :
      Live T roots (s+1) (insert a (insert b rest))

theorem front_back {T roots k av} (h : Front T roots k av) {t S}
    (sub : S ⊆ av) (tail : Live T roots t S) :
    ∃ j ≤ k+t, ∃ start ⊆ roots, Live T roots j start := by
  induction h generalizing S t with
  | start => exact ⟨t,by omega,S,sub,tail⟩
  | @add k av a b o prev ha hb ne fresh ih =>
    by_cases z : word o a b ∈ S
    · let R := S.erase (word o a b)
      have inR : R⊆av := by
        intro x hx
        obtain ⟨nz,hs⟩ := Finset.mem_erase.mp hx
        exact (Finset.mem_insert.mp (sub hs)).resolve_left nz
      have inp : insert a (insert b R) ⊆ av := Finset.insert_subset ha (Finset.insert_subset hb inR)
      have prevTail := Live.join ne (fresh_mono fresh inp) (rest:=R) (by simpa [R,z] using tail)
      obtain ⟨j,hj,st,hs,live⟩ := ih inp prevTail
      exact ⟨j,by omega,st,hs,live⟩
    · have sub' : S⊆av := by
        intro x hx
        rcases Finset.mem_insert.mp (sub hx) with rfl|h
        · exact (z hx).elim
        · exact h
      obtain ⟨j,hj,st,hs,live⟩ := ih sub' tail
      exact ⟨j,by omega,st,hs,live⟩

theorem live_width {T roots t S} (l : Live T roots t S) : S.card≤t+1 := by
  induction l with
  | done => simp
  | @join s R a b o ne fresh tail ih =>
    have zz : word o a b ∉ R := by
      intro h
      have bad := fresh (word o a b) (by simp [stock,h])
      simp [better_self] at bad
    rw [Finset.card_insert_of_notMem zz] at ih
    have x:=Finset.card_insert_le a (insert b R)
    have y:=Finset.card_insert_le b R
    omega

theorem live_sep {T roots t S} (l : Live T roots t S) {p n : Row} (hp : obs T p=true) (hn : obs T n=false) :
    ∃ w∈S, obs w p=true ∧ obs w n=false := by
  induction l with
  | done => exact ⟨T,by simp,hp,hn⟩
  | @join s R a b o ne fresh tail ih =>
    obtain ⟨w,hw,h1,h2⟩ := ih
    rcases Finset.mem_insert.mp hw with rfl|hw
    · rw [obs_word] at h1 h2
      by_cases ha : obs a p=true ∧ obs a n=false
      · exact ⟨a,by simp,ha⟩
      · refine ⟨b,by simp,?_⟩
        cases o <;> cases av : obs a p <;> cases an : obs a n <;>
          cases bv : obs b p <;> cases bn : obs b n <;> simp_all [meetW]
    · exact ⟨w,by simp [hw],h1,h2⟩
end MonoFront64141

namespace MonoFront64141
def Covers (T : W) (roots av : Finset W) (f : Wire) :=
  ∃ w∈stock roots av, Toward (obs T) f (obs w)

theorem in_stock {roots av : Finset W} {x} (hx : x∈av) : x∈stock roots av := by simp [stock,hx]
theorem covered_approx {T roots av f} {w} (h : w∈stock roots av) (eq : f=obs w) : Covers T roots av f :=
  ⟨w,h,eq ▸ toward_refl _ _⟩
theorem covers_mono {T roots av bv f} (sub : av⊆bv) (h : Covers T roots av f) : Covers T roots bv f := by
  obtain ⟨w,hw,ok⟩ := h
  refine ⟨w,?_,ok⟩
  simp only [stock,Finset.mem_insert,Finset.mem_union] at hw ⊢
  exact hw.imp_right (fun e => e.imp_right (fun m => m.imp_right (fun z => sub z)))
theorem covers_const (T : W) (roots av : Finset W) (v : Bool) : Covers T roots av (fun _ => v) := by
  cases v
  · apply covered_approx (w:=0) (by simp [stock]); funext r; simp [obs]
  · apply covered_approx (w:=BitVec.allOnes 25) (by simp [stock]); funext r; simp only [obs,BitVec.getLsbD_allOnes,decide_eq_true r.isLt]
theorem word_idem (o : Bool) (a : W) : word o a a = a := by cases o <;> simp only [word, Bool.false_eq_true,ite_false,ite_true,BitVec.allOnes_and,BitVec.and_allOnes,BitVec.or_allOnes,BitVec.allOnes_or,BitVec.zero_and,BitVec.and_zero,BitVec.or_zero,BitVec.zero_or] <;> simp
theorem word_const_left (o : Bool) (a b : W) (h : a=0 ∨ a=BitVec.allOnes 25) :
    word o a b = a ∨ word o a b = b := by rcases h with rfl|rfl <;> cases o <;> simp only [word, Bool.false_eq_true,ite_false,ite_true,BitVec.allOnes_and,BitVec.and_allOnes,BitVec.or_allOnes,BitVec.allOnes_or,BitVec.zero_and,BitVec.and_zero,BitVec.or_zero,BitVec.zero_or] <;> simp
theorem word_const_right (o : Bool) (a b : W) (h : b=0 ∨ b=BitVec.allOnes 25) :
    word o a b = a ∨ word o a b = b := by rcases h with rfl|rfl <;> cases o <;> simp only [word, Bool.false_eq_true,ite_false,ite_true,BitVec.allOnes_and,BitVec.and_allOnes,BitVec.or_allOnes,BitVec.allOnes_or,BitVec.zero_and,BitVec.and_zero,BitVec.or_zero,BitVec.zero_or] <;> simp
theorem prev_or_const {T roots p av} (front : Front T roots p av) {a} (h : a∈stock roots av) :
    a∈av ∨ (a=0 ∨ a=BitVec.allOnes 25) := by
  simp only [stock,Finset.mem_insert,Finset.mem_union] at h
  rcases h with h|h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inl (front_root front h)
  · exact Or.inl h

theorem cover_gate {T roots p av a b} (front : Front T roots p av)
    (ca : Covers T roots av a) (cb : Covers T roots av b) (o : Bool) :
    ∃ j ≤ p+1, ∃ next, Front T roots j next ∧ av⊆next ∧ Covers T roots next (meetW o a b) := by
  obtain ⟨x,hx,ex⟩ := ca
  obtain ⟨y,hy,ey⟩ := cb
  have ok : Toward (obs T) (meetW o a b) (obs (word o x y)) := by
    rw [obs_word]; exact toward_comb ex ey o
  by_cases f : Fresh T roots av (word o x y)
  · have old : word o x y ∉ stock roots av := fun h => by simpa [better_self] using f _ h
    have forbid : ¬(word o x y = x ∨ word o x y = y) := fun h => by rcases h with e|e <;> apply old <;> simp_all
    have ax : x∈av := (prev_or_const front hx).resolve_right (fun h => forbid (word_const_left o x y h))
    have ay : y∈av := (prev_or_const front hy).resolve_right (fun h => forbid (word_const_right o x y h))
    have ne : x≠y := by rintro rfl; exact forbid (Or.inl (word_idem o x))
    exact ⟨_,Nat.le_refl _,_,Front.add front ax ay ne f,Finset.subset_insert _ _,
      _,in_stock (Finset.mem_insert_self _ _),ok⟩
  · unfold Fresh at f
    push_neg at f
    obtain ⟨w,hw,hit⟩ := f
    exact ⟨p,by omega,av,front,Finset.Subset.refl _,w,hw,toward_trans ok (better_sound (by cases h : better T w (word o x y) <;> simp_all))⟩

theorem finish_front {T roots p av} (front : Front T roots p av) (last : Covers T roots av (obs T))
    (nz : T≠0) (no : T≠BitVec.allOnes 25) : ∃ j ≤ p, ∃ st⊆roots, Live T roots j st := by
  obtain ⟨w,hw,ok⟩ := last
  have e : w=T := obs_inj (funext fun r => ok r rfl)
  subst w
  have mem := (prev_or_const front hw).resolve_right (fun h => h.elim nz no)
  simpa using front_back front (Finset.singleton_subset_iff.mpr mem) (Live.done (T:=T) (roots:=roots))
end MonoFront64141

namespace MonoContract64141

abbrev Row := Fin 25
abbrev Wire := Row → Bool

def comb (isOr : Bool) (a b : Wire) : Wire :=
  if isOr then fun r => a r || b r else fun r => a r && b r

def Constant (a : Wire) : Prop := ∃ b : Bool, a = fun _ => b

noncomputable def wcost (a : Wire) : Nat := by
  classical
  exact if Constant a then 1 else 0

noncomputable def wmass (xs : List Wire) : Nat := (xs.map wcost).sum

def Avail (bank : List Wire) (a : Wire) : Prop := a ∈ bank ∨ Constant a

def Supply (bank xs : List Wire) : Prop := ∀ a ∈ xs, Avail bank a

def Reach (roots : List Wire) : Nat → List Wire → Prop
  | 0, bank => bank = roots
  | p + 1, next => ∃ (op : Bool) (bank : List Wire) (a b : Wire),
      Reach roots p bank ∧ Avail bank a ∧ Avail bank b ∧ next = comb op a b :: bank

def kept {α : Type} (save : Bool) (x : α) (xs : List α) : List α :=
  if save then x :: xs else xs

def Run (goal : Wire) : Nat → List Wire → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op ka kb : Bool) (a b : Wire) (rest : List Wire),
      (a :: b :: rest).Perm zs ∧ Run goal s (comb op a b :: kept ka a (kept kb b rest))

lemma avail_cons {bank : List Wire} {v : Wire} (w : Wire) (h : Avail bank v) :
    Avail (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) id

lemma from_const (op : Bool) {a b : Wire} {bank : List Wire} (h : Constant a ∨ Constant b)
    (ha : Avail bank a) (hb : Avail bank b) : Avail bank (comb op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> cases op <;> cases v
  · exact Or.inr ⟨false, funext fun _ => by simp [comb]⟩
  · simpa [comb] using hb
  · simpa [comb] using hb
  · exact Or.inr ⟨true, funext fun _ => by simp [comb]⟩
  · exact Or.inr ⟨false, funext fun _ => by simp [comb]⟩
  · simpa [comb] using ha
  · simpa [comb] using ha
  · exact Or.inr ⟨true, funext fun _ => by simp [comb]⟩

lemma both_const (op : Bool) {a b : Wire} (ha : Constant a) (hb : Constant b) :
    Constant (comb op a b) := by
  obtain ⟨v, rfl⟩ := ha
  obtain ⟨w, rfl⟩ := hb
  cases op <;> exact ⟨_, rfl⟩

lemma extend_comb (roots : List Wire) {p bank a b} (op : Bool)
    (hp : Reach roots p bank) (ha : Avail bank a) (hb : Avail bank b) :
    ∃ q next, Reach roots q next ∧ Avail next (comb op a b) ∧
      (∀ v, Avail bank v → Avail next v) ∧
      q + wcost a + wcost b ≤ p + 1 + wcost (comb op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_const op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [wcost, ca, cb, both_const op ca cb]
    · simp [wcost, ca, cb]
    · simp [wcost, ca, cb]
    · exact (c.elim ca cb).elim
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p + 1, _, ⟨op, bank, a, b, hp, ha, hb, rfl⟩, Or.inl (by simp),
      fun _ h => avail_cons _ h, by simp [wcost, ca, cb]⟩

lemma wmass_kept (a : Wire) (xs : List Wire) (k : Bool) :
    wmass xs ≤ wmass (kept k a xs) := by
  cases k <;> simp [kept, wmass]

theorem contraction {goal : Wire} (nc : ¬Constant goal) {s ws}
    (h : Run goal s ws) (roots : List Wire) {p bank}
    (hp : Reach roots p bank) (hs : Supply bank ws) :
    ∃ q next, Reach roots q next ∧ Avail next goal ∧ q + wmass ws ≤ p + s := by
  classical
  induction s generalizing ws p bank with
  | zero =>
    have hmem : goal ∈ ws := h.mem_iff.mp (by simp)
    have hlen : wmass ws = wcost goal := by
      have he := (h.map wcost).sum_eq
      simpa [wmass] using he.symm
    exact ⟨p, bank, hp, hs goal hmem, by simp [hlen, wcost, nc]⟩
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, perm, tail⟩ := h
    have hsa : Avail bank a := hs a (perm.mem_iff.mp (by simp))
    have hsb : Avail bank b := hs b (perm.mem_iff.mp (by simp))
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hp hsa hsb
    have ht : Supply T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hz
      · apply inc
        apply hs
        apply perm.mem_iff.mp
        cases ka <;> cases kb <;> simp [kept] at hv ⊢ <;> tauto
    obtain ⟨q, W, hW, hv, hl⟩ := ih tail hT ht
    have hm1 := wmass_kept a (kept kb b rest) ka
    have hm2 := wmass_kept b rest kb
    have hp_eq : wmass ws = wcost a + wcost b + wmass rest := by
      have he := (perm.map wcost).sum_eq
      simpa [wmass, Nat.add_assoc] using he.symm
    have hcons : wmass (comb op a b :: kept ka a (kept kb b rest)) =
        wcost (comb op a b) + wmass (kept ka a (kept kb b rest)) := rfl
    rw [hcons] at hl
    exact ⟨q, W, hW, hv, by omega⟩

def restrictW (f : Row → Row) (a : Wire) : Wire := fun r => a (f r)

lemma kept_map {α β : Type} (f : α → β) (k : Bool) (x : α) (l : List α) :
    (kept k x l).map f = kept k (f x) (l.map f) := by
  cases k <;> rfl

lemma restrict_comb (f : Row → Row) (op : Bool) (a b : Wire) :
    restrictW f (comb op a b) = comb op (restrictW f a) (restrictW f b) := by
  cases op <;> rfl

theorem restrict_run (f : Row → Row) {goal s ws} (h : Run goal s ws) :
    Run (restrictW f goal) s (ws.map (restrictW f)) := by
  induction s generalizing ws with
  | zero => exact h.map _
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, perm, tail⟩ := h
    have ht := ih tail
    simp only [List.map_cons, kept_map, restrict_comb] at ht
    exact ⟨op, ka, kb, restrictW f a, restrictW f b, rest.map (restrictW f),
      by simpa using perm.map (restrictW f), ht⟩

def Toward (goal a b : Wire) : Prop := ∀ r, a r = goal r → b r = goal r

lemma toward_comb {goal a b a' b' : Wire} (op : Bool)
    (ha : Toward goal a a') (hb : Toward goal b b') :
    Toward goal (comb op a b) (comb op a' b') := by
  intro r
  have la := ha r
  have lb := hb r
  cases op <;> cases hg : goal r <;> cases h1 : a r <;> cases h2 : b r <;>
    simp_all [comb]

lemma toward_kept {goal a b : Wire} {xs ys : List Wire} (k : Bool)
    (h : Toward goal a b) (tail : List.Forall₂ (Toward goal) xs ys) :
    List.Forall₂ (Toward goal) (kept k a xs) (kept k b ys) := by
  cases k
  · exact tail
  · exact List.Forall₂.cons h tail

theorem run_toward {goal : Wire} {s ws reps} (h : Run goal s ws)
    (rel : List.Forall₂ (Toward goal) ws reps) : Run goal s reps := by
  induction s generalizing ws reps with
  | zero =>
    obtain ⟨aligned, pairs, perm⟩ := List.perm_comp_forall₂ h rel
    obtain ⟨r, rest, hr, hrest, eq⟩ := List.forall₂_cons_left_iff.mp pairs
    have empty := List.forall₂_nil_left_iff.mp hrest
    have same : r = goal := funext fun i => hr i rfl
    simpa [Run, eq, empty, same] using perm
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, perm, tail⟩ := h
    obtain ⟨aligned, pairs, hp⟩ := List.perm_comp_forall₂ perm rel
    obtain ⟨a', xs, ha, hx, rfl⟩ := List.forall₂_cons_left_iff.mp pairs
    obtain ⟨b', rest', hb, hrest, rfl⟩ := List.forall₂_cons_left_iff.mp hx
    have rel' := List.Forall₂.cons (toward_comb op ha hb)
      (toward_kept ka ha (toward_kept kb hb hrest))
    exact ⟨op, ka, kb, a', b', rest', hp, ih tail rel'⟩

theorem contraction_projected (f : Row → Row) {goal : Wire}
    (nc : ¬Constant (restrictW f goal)) {s ws reps} (h : Run goal s ws)
    (roots : List Wire) {p bank} (hp : Reach roots p bank)
    (rel : List.Forall₂ (Toward (restrictW f goal)) (ws.map (restrictW f)) reps)
    (hs : Supply bank reps) :
    ∃ q next, Reach roots q next ∧ Avail next (restrictW f goal) ∧ q + wmass reps ≤ p + s :=
  contraction nc (run_toward (restrict_run f h) rel) roots hp hs

def constantCheck (a : Wire) : Bool :=
  (List.finRange 25).all (fun r => a r == a 0)

lemma constantCheck_eq_true {a : Wire} : constantCheck a = true ↔ Constant a := by
  constructor
  · intro h
    refine ⟨a 0, funext (fun r => ?_)⟩
    exact beq_iff_eq.mp (List.all_eq_true.mp h r (by simp))
  · rintro ⟨b, rfl⟩
    simp [constantCheck]

lemma nonconstant_of_check {a : Wire} (h : constantCheck a = false) : ¬Constant a := by
  intro hc
  rw [constantCheck_eq_true.mpr hc] at h
  contradiction

lemma wmass_eq_count (xs : List Wire) : wmass xs = xs.countP constantCheck := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change wcost a + wmass xs = (a :: xs).countP constantCheck
    rw [ih, List.countP_cons]
    cases hc : constantCheck a
    · have hn := nonconstant_of_check hc
      simp [wcost, hn]
    · have ht := constantCheck_eq_true.mp hc
      simp [wcost, ht, Nat.add_comm]

def towardCheck (goal a b : Wire) : Bool :=
  (List.finRange 25).all (fun r => a r != goal r || b r == goal r)

lemma toward_of_check {goal a b : Wire} (h : towardCheck goal a b = true) :
    Toward goal a b := by
  intro r hr
  have hi := List.all_eq_true.mp h r (by simp)
  simpa [hr] using hi

def towardListCheck (goal : Wire) : List Wire → List Wire → Bool
  | [], [] => true
  | a :: as, b :: bs => towardCheck goal a b && towardListCheck goal as bs
  | _, _ => false

lemma towardList_of_check {goal : Wire} {as bs : List Wire}
    (h : towardListCheck goal as bs = true) : List.Forall₂ (Toward goal) as bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [towardListCheck]
  | cons a as ih =>
    cases bs with
    | nil => simp [towardListCheck] at h
    | cons b bs =>
      simp only [towardListCheck, Bool.and_eq_true] at h
      exact List.Forall₂.cons (toward_of_check h.1) (ih h.2)

end MonoContract64141

namespace MonoFront64141

theorem reach_front {T : W} {raw : List W} {p bank} (hr : MonoContract64141.Reach (raw.map obs) p bank) :
    ∃ q≤p, ∃ av, Front T raw.toFinset q av ∧
      ∀ v, MonoContract64141.Avail bank v → Covers T raw.toFinset av v := by
  induction p generalizing bank with
  | zero =>
    change bank=raw.map obs at hr
    subst bank
    refine ⟨0,by omega,raw.toFinset,Front.start,?_⟩
    intro v own
    rcases own with hv|⟨b,rfl⟩
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact covered_approx (w:=w) (in_stock (by simpa using hw)) rfl
    · exact covers_const _ _ _ _
  | succ p ih =>
    obtain ⟨o,prev,a,b,hr,ha,hb,rfl⟩ := hr
    obtain ⟨q,hq,av,front,covered⟩ := ih hr
    obtain ⟨j,hj,next,nf,sub,cover⟩ := cover_gate front (covered _ ha) (covered _ hb) o
    refine ⟨j,by omega,next,nf,?_⟩
    intro v hv
    rcases hv with hv|hc
    · rcases List.mem_cons.mp hv with rfl|hm
      · exact cover
      · exact covers_mono sub (covered _ (Or.inl hm))
    · exact covers_mono sub (covered _ (Or.inr hc))

theorem reach_live {T : W} {raw : List W} {p bank} (hr : MonoContract64141.Reach (raw.map obs) p bank)
    (last : MonoContract64141.Avail bank (obs T)) (nz : T≠0) (no : T≠BitVec.allOnes 25) :
    ∃ j ≤ p, ∃ st⊆raw.toFinset, Live T raw.toFinset j st := by
  obtain ⟨q,hq,av,front,ok⟩ := reach_front (T:=T) hr
  obtain ⟨j,hj,st,hs,l⟩ := finish_front front (ok _ last) nz no
  exact ⟨j,by omega,st,hs,l⟩

open PEqualNP.CircuitLowerBounds
def rd (ws : List Wire) (i : Nat) : Wire := ws.getD i (fun _ => false)
def gateWire (ws : List Wire) (g : Gate) : Wire :=
  fun r => g.op.eval (g.inputs.map fun j => rd ws j r)
def wireStep (ws : List Wire) (g : Gate) := ws ++ [gateWire ws g]
def boolStep (ws : List Bool) (g : Gate) := ws ++ [g.op.eval (g.inputs.map fun j => ws.getD j false)]
def legal (g : Gate) := (g.op = .and ∨ g.op = .or) ∧ g.inputs.length≤2

theorem rd_available {ws bank : List Wire} (carry : ∀ w∈ws, MonoContract64141.Avail bank w) (i : Nat) :
    MonoContract64141.Avail bank (rd ws i) := by
  unfold rd List.getD
  cases h : ws[i]? with
  | none => exact Or.inr ⟨false,rfl⟩
  | some v => exact carry _ (List.mem_of_getElem? h)

theorem input_pair {ws : List Wire} {g : Gate} (leg : legal g) {bank} (carry : ∀ w∈ws, MonoContract64141.Avail bank w) :
    ∃ o a b, MonoContract64141.Avail bank a ∧ MonoContract64141.Avail bank b ∧
      gateWire ws g=MonoContract64141.comb o a b := by
  obtain ⟨op,args⟩ := g
  obtain ⟨ops,sz⟩ := leg
  rcases ops with rfl|rfl
  · cases args with
    | nil => exact ⟨false,fun _ => true,fun _ => true,Or.inr ⟨true,rfl⟩,Or.inr ⟨true,rfl⟩,rfl⟩
    | cons i rest =>
      cases rest with
      | nil => exact ⟨false,rd ws i,fun _ => true,rd_available carry _,Or.inr ⟨true,rfl⟩,rfl⟩
      | cons j rest =>
        have eq : rest=[] := by cases rest <;> simp_all
        subst rest
        exact ⟨false,rd ws i,rd ws j,rd_available carry _,rd_available carry _,by funext r; simp [gateWire,GateOp.eval,MonoContract64141.comb]⟩
  · cases args with
    | nil => exact ⟨true,fun _ => false,fun _ => false,Or.inr ⟨false,rfl⟩,Or.inr ⟨false,rfl⟩,rfl⟩
    | cons i rest =>
      cases rest with
      | nil => exact ⟨true,rd ws i,fun _ => false,rd_available carry _,Or.inr ⟨false,rfl⟩,rfl⟩
      | cons j rest =>
        have eq : rest=[] := by cases rest <;> simp_all
        subst rest
        exact ⟨true,rd ws i,rd ws j,rd_available carry _,rd_available carry _,by funext r; simp [gateWire,GateOp.eval,MonoContract64141.comb]⟩

theorem circuit_reach_aux {roots p bank ws} (hr : MonoContract64141.Reach roots p bank)
    (carry : ∀ w∈ws, MonoContract64141.Avail bank w) (gs : List Gate) (lg : ∀ g∈gs,legal g) :
    ∃ st, MonoContract64141.Reach roots (p+gs.length) st ∧
      ∀ w∈gs.foldl wireStep ws, MonoContract64141.Avail st w := by
  induction gs generalizing p bank ws with
  | nil => exact ⟨bank,hr,carry⟩
  | cons g gs ih =>
    obtain ⟨o,a,b,ha,hb,eq⟩ := input_pair (lg g (by simp)) carry
    let st := gateWire ws g :: bank
    have ext : MonoContract64141.Reach roots (p+1) st := ⟨o,bank,a,b,hr,ha,hb,by rw [←eq]⟩
    have supplies : ∀ w∈wireStep ws g, MonoContract64141.Avail st w := by
      intro w hw
      rcases List.mem_append.mp hw with m|m
      · exact MonoContract64141.avail_cons _ (carry _ m)
      · obtain rfl := List.mem_singleton.mp m; exact Or.inl List.mem_cons_self
    obtain ⟨s,hs,ho⟩ := ih ext supplies (fun g h => lg g (List.mem_cons_of_mem _ h))
    exact ⟨s,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hs,ho⟩

theorem eval_rd (ws : List Wire) (i : Nat) (r : Row) : (ws.map (fun v => v r)).getD i false=rd ws i r := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih => cases i with | zero => rfl | succ i => exact ih _
theorem eval_step (ws : List Wire) (g : Gate) (r : Row) :
    (wireStep ws g).map (fun v => v r)=boolStep (ws.map fun v => v r) g := by
  simp only [wireStep,boolStep,gateWire,List.map_append,List.map_cons,List.map_nil,eval_rd]
theorem eval_scan (gs : List Gate) (ws : List Wire) (r : Row) :
    (gs.foldl wireStep ws).map (fun v => v r)=gs.foldl boolStep (ws.map fun v => v r) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih => simp only [List.foldl_cons,ih,eval_step]
theorem circuit_reach {T : W} (raw : List W) (C : Circuit)
    (lg : ∀ g∈C.gates,legal g)
    (ev : ∀ r, C.eval (raw.map fun w => obs w r)=obs T r) :
    ∃ st, MonoContract64141.Reach (raw.map obs) C.gates.length st ∧ MonoContract64141.Avail st (obs T) := by
  obtain ⟨st,hs,ho⟩ := circuit_reach_aux (p:=0) (roots:=raw.map obs) (ws:=raw.map obs) rfl
    (fun w m => Or.inl m) C.gates lg
  have last := rd_available ho C.output
  have eq : rd (C.gates.foldl wireStep (raw.map obs)) C.output=obs T := by
    funext r; rw [←eval_rd,eval_scan]
    rw [List.map_map]
    exact ev r
  exact ⟨st,by simpa using hs,eq ▸ last⟩
end MonoFront64141

namespace MonoFront64141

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

def Dead (T : W) (raw : List W) (k : Nat) (ws : List W) :=
  ∀ t ≤ k, ¬Live T raw.toFinset t ws.toFinset
def canGate (T : W) (raw ws : List W) (z : W) :=
  !((0 :: BitVec.allOnes 25 :: raw ++ ws).any fun u => better T u z)
theorem gate_enabled {T raw ws z} (hf : Fresh T (List.toFinset raw) (List.toFinset ws) z) :
    canGate T raw ws z=true := by
  simp only [canGate,Bool.not_eq_true',List.any_eq_false]
  intro u hu
  simp [hf u (by simpa [stock] using hu)]

def nextOK (T : W) (raw : List W) (k : Nat) (ws : List W) (check : List W → Bool) :=
  !(ws.contains T) && (pairs ws).all fun (a,b,other) =>
    [false,true].all fun o =>
      let z := word o a b
      !(canGate T raw ws z) ||
        (keepChoices a b other).all fun r => decide (k+1 < r.length+1) || check (z::r)

theorem word_comm (o : Bool) (a b : W) : word o a b=word o b a := by
  cases o <;> simp [word,BitVec.and_comm,BitVec.or_comm]

theorem live_zero_shape {T roots S} (h : Live T roots 0 S) : S={T} := by cases h; rfl
theorem live_succ_shape {T roots S t} (h : Live T roots (t+1) S) :
    ∃ (r : Finset W) (a b : W) (o : Bool), a≠b ∧ Fresh T roots S (word o a b) ∧
      Live T roots t (insert (word o a b) r) ∧ S=insert a (insert b r) := by
  cases h with | join e f c => exact ⟨_,_,_,_,e,f,c,rfl⟩

theorem next_dead {T raw k ws check} (nd : ws.Nodup) (ok : nextOK T raw k ws check=true)
    (sound : ∀ s, s.Nodup → check s=true → Dead T raw k s) : Dead T raw (k+1) ws := by
  intro t ht h
  simp only [nextOK,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have out : T∉ws := by simpa using ok.1
  cases t with
  | zero =>
    have e : ws.toFinset={T} := live_zero_shape h
    apply out; exact List.mem_toFinset.mp (e ▸ Finset.mem_singleton_self T)
  | succ t =>
    obtain ⟨r,a,b,o,ne,hf,tail,hs⟩ := live_succ_shape h
    have ha : a∈ws := List.mem_toFinset.mp (by rw [hs]; simp)
    have hb : b∈ws := List.mem_toFinset.mp (by rw [hs]; simp)
    have act : ∀ (x y : W) (l : List W), (x,y,l)∈pairs ws →
        ws.Perm (x::y::l) → ws.toFinset=insert x (insert y r) →
        word o x y=word o a b → False := by
      intro x y l mem perm eq zw
      obtain ⟨rest,hrest,drest,hr⟩ := recover_kept perm nd eq
      have znot : word o a b∉rest := by
        intro hz
        have hw : word o a b∈ws.toFinset := by rw [eq]; simp [←hr,hz]
        have f := hf (word o a b) (in_stock hw)
        simp [better_self] at f
      have dn : (word o a b::rest).Nodup := List.nodup_cons.mpr ⟨znot,drest⟩
      have tail' : Live T raw.toFinset t (word o a b::rest).toFinset := by simpa [hr] using tail
      have width := live_width tail'
      rw [List.toFinset_card_of_nodup dn] at width
      have lean : ¬ k+1 < rest.length+1 := by simp at width; omega
      have gates := List.all_eq_true.mp (List.all_eq_true.mp ok.2 _ mem) o (by cases o <;> simp)
      rw [zw] at gates
      simp only [gate_enabled hf,Bool.not_true,Bool.false_or] at gates
      have hit := List.all_eq_true.mp gates _ hrest
      simp [lean] at hit
      exact sound _ dn hit t (by omega) tail'
    obtain ⟨l,mem,pm⟩ := pick_two ha hb ne
    rcases mem with m|m
    · exact act _ _ _ m pm hs rfl
    · exact act _ _ _ m (pm.trans (List.Perm.swap _ _ _)) (hs.trans (Finset.insert_comm _ _ _)) (word_comm _ _ _)

def counter (T : W) (p n : Row) (ws : List W) :=
  obs T p && !obs T n && !(ws.any fun w => obs w p && !obs w n)
theorem counter_dead {T raw k p n ws} (hit : counter T p n ws=true) : Dead T raw k ws := by
  intro t ht h
  simp only [counter,Bool.and_eq_true,Bool.not_eq_true'] at hit
  obtain ⟨w,hw,ea,eb⟩ := live_sep h hit.1.1 hit.1.2
  have wh := List.any_eq_false.mp hit.2 w (List.mem_toFinset.mp hw)
  simp [ea,eb] at wh

def baseOK (T : W) (ws : List W) := !ws.contains T
theorem base_dead {T raw ws} (ok : baseOK T ws=true) : Dead T raw 0 ws := by
  intro t ht h
  have e : t=0 := by omega
  subst t
  have he : ws.toFinset={T} := live_zero_shape h
  have hm : T∈ws := List.mem_toFinset.mp (he ▸ Finset.mem_singleton_self _)
  simp [baseOK,hm] at ok
end MonoFront64141

namespace MonoSlice64141

open MonoContract64141
open MonoFront64141 (W obs word obs_word Live Fresh stock better better_self better_sound obs_inj)

private lemma live_to_run_aux {T roots t S}
    (live : Live T roots t S) {ws : List W} (nd : ws.Nodup)
    (eqv : ws.toFinset = S) : Run (obs T) t (ws.map obs) := by
  induction live generalizing ws with
  | done =>
    have perm : [T].Perm ws :=
      List.perm_of_nodup_nodup_toFinset_eq (by simp) nd (by simp [eqv])
    exact perm.map _
  | @join s rest a b op ne fresh tail ih =>
    let z := word op a b
    have zFresh : z ∉ insert a (insert b rest) := by
      intro hz
      have hzStock : z ∈ stock roots (insert a (insert b rest)) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz))
      have hf := fresh z hzStock
      rw [better_self] at hf
      contradiction
    let base := ((rest.erase a).erase b).toList
    let ka := decide (a ∈ rest)
    let kb := decide (b ∈ rest)
    let survivors := kept ka a (kept kb b base)
    have hBase : base.toFinset = (rest.erase a).erase b := by simp [base]
    have noA : a ∉ base := by simp [base]
    have noB : b ∉ base := by simp [base]
    have nBase : base.Nodup := Finset.nodup_toList _
    have nSurvivors : survivors.Nodup := by
      cases ha : ka <;> cases hb : kb <;> simp [survivors, kept, ha, hb, nBase, noA, noB, ne]
    have hSurvivors : survivors.toFinset = rest := by
      have keepSet (c : Bool) (x : W) (l : List W) :
          (kept c x l).toFinset = if c then insert x l.toFinset else l.toFinset := by
        cases c <;> simp [kept]
      change (kept ka a (kept kb b base)).toFinset = rest
      rw [keepSet, keepSet, hBase]
      ext x
      by_cases ha : a ∈ rest <;> by_cases hb : b ∈ rest <;>
        by_cases xa : x = a <;> by_cases xb : x = b <;> simp_all [ka, kb]
    have noZ : z ∉ survivors := by
      intro hz
      have hm : z ∈ rest := hSurvivors ▸ List.mem_toFinset.mpr hz
      exact zFresh (by simp [hm])
    have mapped := ih (ws := z :: survivors)
      (List.nodup_cons.mpr ⟨noZ, nSurvivors⟩) (by simp [z, hSurvivors])
    have perm : (a :: b :: base).Perm ws := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [ne, noA, noB, nBase]) nd
      rw [eqv]
      ext x
      by_cases xa : x = a <;> by_cases xb : x = b <;> simp_all
    change Run (obs T) s ((z :: kept ka a (kept kb b base)).map obs) at mapped
    simp only [List.map_cons, kept_map, z, obs_word] at mapped
    exact ⟨op, ka, kb, obs a, obs b, base.map obs, perm.map _, mapped⟩

theorem live_to_run {T roots t} {ws : List W}
    (live : Live T roots t ws.toFinset) (nd : ws.Nodup) :
    Run (obs T) t (ws.map obs) :=
  live_to_run_aux live nd rfl

def pickRow (rows : List Nat) (i : Row) : Row :=
  ⟨rows.getD i.val 0 % 25, Nat.mod_lt _ (by decide)⟩

def projectWord (rows : List Nat) (w : W) : W :=
  (BitVec.ofBoolListLE (List.ofFn (fun i : Row => obs w (pickRow rows i)))).cast (by simp)

lemma obs_projectWord (rows : List Nat) (w : W) :
    obs (projectWord rows w) = restrictW (pickRow rows) (obs w) := by
  funext r
  change (projectWord rows w).getLsbD r.val = obs w (pickRow rows r)
  unfold projectWord
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]

def ones : W := BitVec.allOnes 25

lemma obs_zero : obs (0 : W) = (fun _ => false) := by
  funext r
  simp [obs]

lemma obs_ones : obs ones = (fun _ => true) := by
  funext r
  simp only [obs, ones, BitVec.getLsbD_allOnes, r.isLt, decide_true]

def constWord (w : W) : Bool := w == 0 || w == ones

lemma constWord_sound {w : W} (h : constWord w = true) : Constant (obs w) := by
  simp only [constWord, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | rfl
  · exact ⟨false, obs_zero⟩
  · exact ⟨true, obs_ones⟩

lemma constWord_complete {w : W} (h : Constant (obs w)) : constWord w = true := by
  obtain ⟨b, hb⟩ := h
  cases b
  · have eq := obs_inj (hb.trans obs_zero.symm)
    simp [constWord, eq]
  · have eq := obs_inj (hb.trans obs_ones.symm)
    simp [constWord, eq]

lemma nonconstant_of_word {w : W} (h : constWord w = false) : ¬Constant (obs w) := by
  intro hc
  rw [constWord_complete hc] at h
  contradiction

def constCount (ws : List W) : Nat := ws.countP constWord

lemma wmass_obs (ws : List W) : wmass (ws.map obs) = constCount ws := by
  classical
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change wcost (obs w) + wmass (ws.map obs) = (w :: ws).countP constWord
    rw [ih, List.countP_cons]
    cases h : constWord w with
    | false => simp [wcost, constCount, nonconstant_of_word h]
    | true => simp [wcost, constCount, constWord_sound h, Nat.add_comm]

def numAvail (bank : List W) (w : W) : Bool := constWord w || bank.contains w

lemma numAvail_sound {bank : List W} {w : W} (h : numAvail bank w = true) :
    Avail (bank.map obs) (obs w) := by
  simp only [numAvail, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  rcases h with hc | hm
  · exact Or.inr (constWord_sound hc)
  · exact Or.inl (List.mem_map_of_mem hm)

abbrev Prefix := List (Bool × Nat × Nat)

def prefixGate (bank : List W) (gate : Bool × Nat × Nat) : W :=
  word gate.1 (bank.getD gate.2.1 0) (bank.getD gate.2.2 0)

def prefixBank (bank : List W) : Prefix → List W
  | [] => bank
  | gate :: gates => prefixBank (prefixGate bank gate :: bank) gates

private lemma prefixGet_avail (bank : List W) (i : Nat) :
    Avail (bank.map obs) (obs (bank.getD i 0)) := by
  simp only [List.getD_eq_getElem?_getD]
  cases hi : bank[i]? with
  | none => exact Or.inr ⟨false, obs_zero⟩
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? hi))

lemma prefix_reach_append (program : Prefix) (roots : List Wire) {p : Nat} {bank : List W}
    (reach : Reach roots p (bank.map obs)) :
    Reach roots (p + program.length) ((prefixBank bank program).map obs) := by
  induction program generalizing p bank with
  | nil => simpa [prefixBank] using reach
  | cons gate tail ih =>
    obtain ⟨op, i, j⟩ := gate
    have ext : Reach roots (p + 1) ((prefixGate bank (op,i,j) :: bank).map obs) := by
      refine ⟨op, _, _, _, reach, prefixGet_avail bank i, prefixGet_avail bank j, ?_⟩
      simp only [prefixGate, List.map_cons, obs_word]
      rfl
    simpa [prefixBank, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih ext

theorem prefix_reach (roots : List W) (program : Prefix) :
    Reach (roots.map obs) program.length ((prefixBank roots program).map obs) := by
  simpa using prefix_reach_append program (roots.map obs) (p := 0) (bank := roots) rfl

def Lower (roots : List W) (goal : W) (L : Nat) : Prop :=
  ∀ p bank, Reach (roots.map obs) p bank → Avail bank (obs goal) → L ≤ p

def repsCheck (rows : List Nat) (goal : W) (bank : List W) : List W → List W → Bool
  | [], [] => true
  | w :: ws, r :: reps => better goal r (projectWord rows w) && numAvail bank r &&
      repsCheck rows goal bank ws reps
  | _, _ => false

lemma repsCheck_sound {rows : List Nat} {goal : W} {bank ws reps : List W}
    (check : repsCheck rows goal bank ws reps = true) :
    List.Forall₂ (Toward (obs goal)) ((ws.map obs).map (restrictW (pickRow rows))) (reps.map obs)
      ∧ Supply (bank.map obs) (reps.map obs) := by
  induction ws generalizing reps with
  | nil =>
    cases reps with
    | nil => exact ⟨List.Forall₂.nil, by simp [Supply]⟩
    | cons r rs => simp [repsCheck] at check
  | cons w ws ih =>
    cases reps with
    | nil => simp [repsCheck] at check
    | cons r rs =>
      simp only [repsCheck, Bool.and_eq_true] at check
      obtain ⟨⟨hbetter, havail⟩, htail⟩ := check
      obtain ⟨paired, supplied⟩ := ih htail
      have head : Toward (obs goal) (restrictW (pickRow rows) (obs w)) (obs r) := by
        rw [← obs_projectWord]
        exact better_sound hbetter
      refine ⟨List.Forall₂.cons head paired, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact numAvail_sound havail
      · exact supplied w hw

def sliceCheck (rows : List Nat) (parent child : W) (roots : List W)
    (program : Prefix) (ws reps : List W) (c : Nat) : Bool :=
  rows.length == 25 && projectWord rows parent == child && !constWord child &&
    repsCheck rows child (prefixBank roots program) ws reps && decide (c ≤ constCount reps)

theorem slice_bound_of_check {rows : List Nat} {parent child : W} {roots : List W}
    {program : Prefix} {ws reps : List W} {c L : Nat}
    (ok : sliceCheck rows parent child roots program ws reps c = true)
    (lower : Lower roots child L)
    {parentRoots t} (live : Live parent parentRoots t ws.toFinset) (nd : ws.Nodup) :
    L + c ≤ t + program.length := by
  simp only [sliceCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨_, hgoal⟩, hn⟩, hcheck⟩, hmass⟩ := ok
  have nchild : ¬Constant (obs child) := nonconstant_of_word (by simpa using hn)
  have goalEq := (obs_projectWord rows parent).symm.trans (congrArg obs hgoal)
  have nc : ¬Constant (restrictW (pickRow rows) (obs parent)) := by simpa only [goalEq] using nchild
  obtain ⟨paired, supplied⟩ := repsCheck_sound hcheck
  have related :
      List.Forall₂ (Toward (restrictW (pickRow rows) (obs parent)))
        ((ws.map obs).map (restrictW (pickRow rows))) (reps.map obs) := by
    simpa only [goalEq] using paired
  obtain ⟨q, next, hreach, havail, hbound⟩ :=
    contraction_projected (pickRow rows) nc (live_to_run live nd) (roots.map obs)
      (prefix_reach roots program) related supplied
  have lb := lower q next hreach (by simpa only [goalEq] using havail)
  rw [wmass_obs] at hbound
  omega

structure BoundPool where
  rows : List Nat
  target : W
  roots : List W
  program : Prefix
  bank : List W
  lower : Nat
  deriving Inhabited

def validPool (parent : W) (pool : BoundPool) : Bool :=
  pool.rows.length == 25 && projectWord pool.rows parent == pool.target &&
    !constWord pool.target && pool.bank == prefixBank pool.roots pool.program

def chooseRep (goal : W) (bank : List W) (wire : W) : Option W :=
  if better goal 0 wire then some 0
  else if better goal ones wire then some ones
  else bank.find? (fun r => better goal r wire)

lemma chooseRep_sound {goal wire : W} {bank : List W} {r : W}
    (found : chooseRep goal bank wire = some r) :
    better goal r wire = true ∧ numAvail bank r = true := by
  by_cases h0 : better goal 0 wire = true
  · rw [chooseRep, ite_eq_left h0] at found
    have hEq := Option.some.inj found
    subst r
    exact ⟨h0, by simp [numAvail, constWord]⟩
  · by_cases h1 : better goal ones wire = true
    · rw [chooseRep, ite_eq_right h0, ite_eq_left h1] at found
      have hEq := Option.some.inj found
      subst r
      exact ⟨h1, by simp [numAvail, constWord]⟩
    · rw [chooseRep, ite_eq_right h0, ite_eq_right h1] at found
      have hb := List.find?_some found
      have hmem := List.mem_of_find?_eq_some found
      exact ⟨hb, by simp [numAvail, hmem]⟩

def chooseReps (rows : List Nat) (goal : W) (bank : List W) : List W → Option (List W)
  | [] => some []
  | w :: ws => do
      let r ← chooseRep goal bank (projectWord rows w)
      let rs ← chooseReps rows goal bank ws
      pure (r :: rs)

lemma chooseReps_sound {rows : List Nat} {goal : W} {bank ws reps : List W}
    (found : chooseReps rows goal bank ws = some reps) :
    repsCheck rows goal bank ws reps = true := by
  induction ws generalizing reps with
  | nil =>
    simp [chooseReps] at found
    subst reps
    rfl
  | cons w ws ih =>
    cases h1 : chooseRep goal bank (projectWord rows w) with
    | none => simp [chooseReps, h1] at found
    | some r =>
      cases h2 : chooseReps rows goal bank ws with
      | none => simp [chooseReps, h1, h2] at found
      | some rs =>
        simp [chooseReps, h1, h2] at found
        subst reps
        have hr := chooseRep_sound h1
        simp [repsCheck, hr.1, hr.2, ih h2]

def poolCut (pool : BoundPool) (cap : Nat) (ws : List W) : Bool :=
  match chooseReps pool.rows pool.target pool.bank ws with
  | none => false
  | some reps => decide (cap + pool.program.length < pool.lower + constCount reps)

theorem poolCut_sound {parent : W} {pool : BoundPool} {cap : Nat} {ws : List W}
    (valid : validPool parent pool = true)
    (lower : Lower pool.roots pool.target pool.lower)
    (cut : poolCut pool cap ws = true)
    {parentRoots t} (live : Live parent parentRoots t ws.toFinset) (nd : ws.Nodup)
    (fits : t ≤ cap) : False := by
  cases h : chooseReps pool.rows pool.target pool.bank ws with
  | none => simp [poolCut, h] at cut
  | some reps =>
    have hlt : cap + pool.program.length < pool.lower + constCount reps := by
      simpa [poolCut, h] using cut
    have checked := chooseReps_sound h
    simp only [validPool, Bool.and_eq_true, beq_iff_eq] at valid
    obtain ⟨⟨⟨hlen, hgoal⟩, hnon⟩, hbank⟩ := valid
    have ok : sliceCheck pool.rows parent pool.target pool.roots pool.program ws reps
        (constCount reps) = true := by
      unfold sliceCheck
      rw [← hbank]
      simp [hlen, hgoal, hnon, checked]
    have bound := slice_bound_of_check ok lower live nd
    omega

end MonoSlice64141

namespace MonoDirect64141

open MonoContract64141 MonoSlice64141
open MonoFront64141 (W obs word obs_word Live better better_self better_sound obs_inj)

def betterOn (mask goal a z : W) : Bool :=
  better goal (a &&& mask) (z &&& mask)

lemma better_complete {T a z : W} (h : Toward (obs T) (obs z) (obs a)) :
    better T a z = true := by
  simp only [better, Bool.and_eq_true, beq_iff_eq]
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    have hv := h ⟨i,hi⟩ <;>
    cases ha : a.getLsbD i <;> cases hz : z.getLsbD i <;> cases ht : T.getLsbD i <;>
    simp_all [obs]

lemma rows_in_mask {rows : List Nat} {mask : W}
    (covers : projectWord rows mask = ones) (r : Row) :
    obs mask (pickRow rows r) = true := by
  have eq := congrArg obs covers
  rw [obs_projectWord, obs_ones] at eq
  exact congrFun eq r

lemma obs_mask {w mask : W} {r : Row} (cover : obs mask r = true) :
    obs (w &&& mask) r = obs w r := by
  change obs (word false w mask) r = obs w r
  rw [obs_word]
  simp [MonoFront64141.meetW, cover]

lemma betterOn_project {rows : List Nat} {mask goal child a z : W}
    (cover : projectWord rows mask = ones)
    (target : projectWord rows goal = child)
    (good : betterOn mask goal a z = true) :
    Toward (obs child) (obs (projectWord rows z)) (obs (projectWord rows a)) := by
  rw [obs_projectWord rows z, obs_projectWord rows a, ← target, obs_projectWord rows goal]
  intro r h
  have hMask := rows_in_mask cover r
  have hBetter := better_sound good (pickRow rows r)
  rw [obs_mask hMask, obs_mask hMask] at hBetter
  exact hBetter h

lemma projectWord_zero (rows : List Nat) : projectWord rows (0 : W) = 0 := by
  apply obs_inj
  rw [obs_projectWord, obs_zero]
  rfl

lemma projectWord_ones (rows : List Nat) : projectWord rows ones = ones := by
  apply obs_inj
  rw [obs_projectWord, obs_ones]
  rfl

structure DirectPool where
  data : BoundPool
  parent : W
  mask : W
  lifts : List (W × W)
  deriving Inhabited

def liftCheck (pool : DirectPool) (pair : W × W) : Bool :=
  numAvail pool.data.bank pair.1 &&
    better pool.data.target pair.1 (projectWord pool.data.rows pair.2)

def validDirectPool (parent : W) (pool : DirectPool) : Bool :=
  validPool parent pool.data && pool.parent == parent &&
    projectWord pool.data.rows pool.mask == ones && pool.lifts.all (liftCheck pool)

def chooseDirectRep (pool : DirectPool) (w : W) : Option W :=
  if betterOn pool.mask pool.parent 0 w then some 0
  else if betterOn pool.mask pool.parent ones w then some ones
  else (pool.lifts.find? (fun p => betterOn pool.mask pool.parent p.2 w)).map Prod.fst

private lemma chooseDirectRep_lift {pool : DirectPool} {w r : W}
    (lifted : pool.lifts.all (liftCheck pool) = true)
    (found : chooseDirectRep pool w = some r) :
    ∃ lift : W, betterOn pool.mask pool.parent lift w = true ∧
      numAvail pool.data.bank r = true ∧
      better pool.data.target r (projectWord pool.data.rows lift) = true := by
  by_cases h0 : betterOn pool.mask pool.parent 0 w = true
  · rw [chooseDirectRep, ite_eq_left h0] at found
    have eq := Option.some.inj found
    subst r
    exact ⟨0, h0, by simp [numAvail, constWord], by rw [projectWord_zero, better_self]⟩
  · by_cases h1 : betterOn pool.mask pool.parent ones w = true
    · rw [chooseDirectRep, ite_eq_right h0, ite_eq_left h1] at found
      have eq := Option.some.inj found
      subst r
      exact ⟨ones, h1, by simp [numAvail, constWord], by rw [projectWord_ones, better_self]⟩
    · rw [chooseDirectRep, ite_eq_right h0, ite_eq_right h1] at found
      cases hp : pool.lifts.find? (fun p => betterOn pool.mask pool.parent p.2 w) with
      | none => simp [hp] at found
      | some pair =>
        rw [hp] at found
        have eq : pair.1 = r := Option.some.inj found
        subst r
        have checked := List.all_eq_true.mp lifted pair (List.mem_of_find?_eq_some hp)
        simp only [liftCheck, Bool.and_eq_true] at checked
        have hit : betterOn pool.mask pool.parent pair.2 w = true :=
          List.find?_some (p := fun a : W × W => betterOn pool.mask pool.parent a.2 w) hp
        exact ⟨pair.2, hit, checked.1, checked.2⟩

lemma chooseDirectRep_sound {parent : W} {pool : DirectPool} {w r : W}
    (valid : validDirectPool parent pool = true) (found : chooseDirectRep pool w = some r) :
    better pool.data.target r (projectWord pool.data.rows w) = true ∧
      numAvail pool.data.bank r = true := by
  simp only [validDirectPool, Bool.and_eq_true, beq_iff_eq] at valid
  obtain ⟨⟨⟨poolValid, parentEq⟩, covered⟩, lifted⟩ := valid
  simp only [validPool, Bool.and_eq_true, beq_iff_eq] at poolValid
  obtain ⟨⟨⟨_, target⟩, _⟩, _⟩ := poolValid
  obtain ⟨lift, direct, avail, agrees⟩ := chooseDirectRep_lift lifted found
  rw [parentEq] at direct
  have h := betterOn_project covered target direct
  exact ⟨better_complete (fun row hr => better_sound agrees row (h row hr)), avail⟩

def directReps (pool : DirectPool) : List W → Option (List W)
  | [] => some []
  | w :: ws => do
      let r ← chooseDirectRep pool w
      let rs ← directReps pool ws
      pure (r :: rs)

lemma directReps_sound {parent : W} {pool : DirectPool} {ws reps : List W}
    (valid : validDirectPool parent pool = true)
    (found : directReps pool ws = some reps) :
    repsCheck pool.data.rows pool.data.target pool.data.bank ws reps = true := by
  induction ws generalizing reps with
  | nil =>
    simp [directReps] at found
    subst reps
    rfl
  | cons w ws ih =>
    cases h1 : chooseDirectRep pool w with
    | none => simp [directReps, h1] at found
    | some r =>
      cases h2 : directReps pool ws with
      | none => simp [directReps, h1, h2] at found
      | some rs =>
        simp [directReps, h1, h2] at found
        subst reps
        have hr := chooseDirectRep_sound valid h1
        simp [repsCheck, hr.1, hr.2, ih h2]

def directPoolCut (pool : DirectPool) (cap : Nat) (ws : List W) : Bool :=
  match directReps pool ws with
  | none => false
  | some reps => decide (cap + pool.data.program.length < pool.data.lower + constCount reps)

theorem directPoolCut_sound {parent : W} {pool : DirectPool} {cap : Nat} {ws : List W}
    (valid : validDirectPool parent pool = true)
    (lower : Lower pool.data.roots pool.data.target pool.data.lower)
    (cut : directPoolCut pool cap ws = true)
    {parentRoots t} (live : Live parent parentRoots t ws.toFinset) (nd : ws.Nodup)
    (fits : t ≤ cap) : False := by
  cases h : directReps pool ws with
  | none => simp [directPoolCut, h] at cut
  | some reps =>
    have hlt : cap + pool.data.program.length < pool.data.lower + constCount reps := by
      simpa [directPoolCut, h] using cut
    have checked := directReps_sound valid h
    simp only [validDirectPool, Bool.and_eq_true, beq_iff_eq] at valid
    have poolValid := valid.1.1.1
    simp only [validPool, Bool.and_eq_true, beq_iff_eq] at poolValid
    obtain ⟨⟨⟨hlen, hgoal⟩, hnon⟩, hbank⟩ := poolValid
    have ok : sliceCheck pool.data.rows parent pool.data.target pool.data.roots
        pool.data.program ws reps (constCount reps) = true := by
      unfold sliceCheck
      rw [← hbank]
      simp [hlen, hgoal, hnon, checked]
    have bound := slice_bound_of_check ok lower live nd
    omega

end MonoDirect64141

namespace MonoFront64141
open MonoSlice64141 MonoDirect64141
abbrev Judge := List W → Bool
def Valid (T : W) (raw : List W) (k : Nat) (f : Judge) :=
  ∀ ws, ws.Nodup → f ws=true → Dead T raw k ws
def failPair (T : W) (pairs : List (Row × Row)) (ws : List W) :=
  pairs.any fun (a,b) => counter T a b ws
theorem failPair_sound {T raw k ps} : Valid T raw k (failPair T ps) := by
  intro ws nd hit
  obtain ⟨⟨a,b⟩,_,yes⟩ := List.any_eq_true.mp hit
  exact counter_dead yes
def widthTest (k : Nat) (ws : List W) := decide (k+1 < ws.length)
theorem width_valid {T raw k} : Valid T raw k (widthTest k) := by
  intro ws nd yes t ht h
  have w := live_width h
  rw [List.toFinset_card_of_nodup nd] at w
  have too : k+1 < ws.length := of_decide_eq_true yes
  omega
theorem or_valid {T raw k f g} (hf : Valid T raw k f) (hg : Valid T raw k g) :
    Valid T raw k (fun ws => f ws || g ws) := by
  intro ws nd hit
  rcases Bool.or_eq_true_iff.mp hit with h|h
  · exact hf _ nd h
  · exact hg _ nd h

def rootCheck (raw : List W) (test : Judge) := raw.sublists.all test
theorem root_lower {T raw L} (nd : raw.Nodup) (nz : T≠0) (no : T≠BitVec.allOnes 25)
    {test : Judge} (check : rootCheck raw test=true) (good : Valid T raw L test) :
    Lower raw T (L+1) := by
  intro p bank reach last
  by_contra! small
  obtain ⟨j,hj,S,sub,live⟩ := reach_live reach last nz no
  let ws := raw.filter (fun w => decide (w∈S))
  have n : ws.Nodup := nd.filter _
  have m : ws∈raw.sublists := List.mem_sublists.mpr List.filter_sublist
  have eq : ws.toFinset=S := by
    ext x
    constructor
    · intro hx; simpa [ws] using (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
    · intro hx; exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp (sub hx),by simp [hx]⟩)
  exact good _ n (List.all_eq_true.mp check _ m) j (by omega) (eq ▸ live)

def brute (T : W) (raw : List W) (ps : List (Row × Row)) : Nat → Judge
  | 0 => baseOK T
  | k+1 => fun ws => widthTest (k+1) ws || failPair T ps ws ||
    nextOK T raw k ws (brute T raw ps k)
theorem brute_valid (T : W) (raw : List W) (ps : List (Row × Row)) (k : Nat) : Valid T raw k (brute T raw ps k) := by
  induction k with
  | zero => exact fun _ _ hit => base_dead hit
  | succ k ih =>
    apply or_valid (or_valid width_valid failPair_sound)
    exact fun _ nd ok => next_dead nd ok ih

def poolValid {T raw k} (p : DirectPool) (h : validDirectPool T p=true)
    (lb : Lower p.data.roots p.data.target p.data.lower) : Valid T raw k (directPoolCut p k) :=
  fun _ nd cut _ le live => directPoolCut_sound h lb cut live nd le
end MonoFront64141

namespace MonoFront64141
open MonoSlice64141 MonoDirect64141
inductive MapTree (α : Type) where
  | nil
  | node (key : Nat) (v : α) (left right : MapTree α)
  deriving Inhabited
def MapTree.find? {α} (k : Nat) : MapTree α → Option α
  | .nil => none
  | .node c x l r => if k=c then some x else if k<c then l.find? k else r.find? k
def MapTree.all {α} (p : α → Bool) : MapTree α → Bool
  | .nil => true
  | .node _ x l r => p x && l.all p && r.all p
def MapTree.Every {α} (p : α → Prop) : MapTree α → Prop
  | .nil => True
  | .node _ x l r => p x ∧ l.Every p ∧ r.Every p
theorem MapTree.map_valid {α} {l : MapTree α} {p : α → Bool} {q : α → Prop}
    (eval : l.all p=true) (act : ∀ x, p x=true → q x) : l.Every q := by
  induction l with
  | nil => trivial
  | node k x a b ha hb =>
    simp only [all,Bool.and_eq_true] at eval
    exact ⟨act _ eval.1.1,ha eval.1.2,hb eval.2⟩
theorem MapTree.member {α p k} {t : MapTree α} {v} (h : t.Every p) (m : t.find? k=some v) : p v := by
  induction t with
  | nil => simp [find?] at m
  | node c z a b ha hb =>
    simp only [find?] at m
    split at m
    · obtain rfl:=Option.some.inj m; exact h.1
    · split at m
      · exact ha h.2.1 m
      · exact hb h.2.2 m

structure PlanNode where
  ws : List W
  pairs : List (Row × Row)
  pools : List Nat
  deriving Inhabited
def stateHash (ws : List W) := ws.foldl (fun h w => h+(w.toNat+71)^3) 0
def memberTest (tab : MapTree PlanNode) (ws : List W) :=
  match tab.find? (stateHash ws) with
  | none => false
  | some n => decide (ws.toFinset=n.ws.toFinset)
def Consistent (T : W) (raw : List W) (k : Nat) (tab : MapTree PlanNode) :=
  tab.Every fun n => Dead T raw k n.ws
theorem table_valid {T raw k tab} (cover : Consistent T raw k tab) : Valid T raw k (memberTest tab) := by
  intro ws nd hit
  unfold memberTest at hit
  split at hit
  · contradiction
  next node e =>
    have same := of_decide_eq_true hit
    intro t le run
    exact MapTree.member cover e t le (same ▸ run)

structure Annotated where
  item : DirectPool
  low : Lower item.data.roots item.data.target item.data.lower

def poolDBValid (T : W) (db : MapTree Annotated) := db.Every fun p => validDirectPool T p.item=true
def usePool (db : MapTree Annotated) (cap : Nat) (id : Nat) (ws : List W) :=
  match db.find? id with | none => false | some p => directPoolCut p.item cap ws
theorem usePool_valid {T raw k db id} (ok : poolDBValid T db) : Valid T raw k (usePool db k id) := by
  intro ws nd hit
  unfold usePool at hit
  split at hit
  · contradiction
  next p e =>
    have v : validDirectPool T p.item=true := MapTree.member (p:=fun q : Annotated => validDirectPool T q.item=true) ok e
    exact poolValid p.item v p.low _ nd hit
def known (db : MapTree Annotated) (T : W) (k : Nat) (next : Judge) (node : PlanNode) (ws : List W) :=
  failPair T node.pairs ws || next ws || node.pools.any (fun i => usePool db k i ws)
theorem known_valid {T raw k next db} (np : Valid T raw k next) (ok : poolDBValid T db) (node) :
    Valid T raw k (known db T k next node) := by
  apply or_valid (or_valid failPair_sound np)
  intro ws nd hit
  obtain ⟨i,_,cut⟩ := List.any_eq_true.mp hit
  exact usePool_valid ok _ nd cut

def stepTest (db : MapTree Annotated) (T : W) (raw : List W) (k : Nat) (next : Judge) (node : PlanNode) :=
  decide node.ws.Nodup && nextOK T raw k node.ws (known db T k next node)
theorem level_sound {T raw k db next tab} (n : Valid T raw k next) (p : poolDBValid T db)
    (h : tab.all (stepTest db T raw k next)=true) : Consistent T raw (k+1) tab := by
  apply MapTree.map_valid h
  intro node yes
  simp only [stepTest,Bool.and_eq_true,decide_eq_true_eq] at yes
  exact next_dead yes.1 yes.2 (known_valid n p node)
end MonoFront64141

namespace MonoAuto64141

open MonoContract64141 MonoSlice64141 MonoDirect64141
open MonoFront64141 (W obs word obs_word Live Fresh stock better better_sound obs_inj Dead)

def rowPermCheck (rows : List Nat) : Bool :=
  rows.length == 25 && (List.finRange 25).all (fun r => rows.contains r.val)

lemma pickRow_surj {rows : List Nat} (ok : rowPermCheck rows = true) :
    Function.Surjective (pickRow rows) := by
  simp only [rowPermCheck, Bool.and_eq_true, beq_iff_eq] at ok
  intro r
  have hc := List.all_eq_true.mp ok.2 r (by simp)
  have hm : r.val ∈ rows := by simpa using hc
  obtain ⟨i, h, got⟩ := List.mem_iff_getElem.mp hm
  have hi : i < 25 := ok.1 ▸ h
  refine ⟨⟨i,hi⟩, Fin.ext ?_⟩
  change rows.getD i 0 % 25 = r.val
  rw [List.getD_eq_getElem?_getD, getElem?_pos rows i h, Option.getD_some, got,
    Nat.mod_eq_of_lt r.isLt]

lemma projectWord_injective {rows : List Nat} (surj : Function.Surjective (pickRow rows)) :
    Function.Injective (projectWord rows) := by
  intro a b eq
  apply obs_inj
  funext r
  obtain ⟨i, hi⟩ := surj r
  have same := congrArg obs eq
  rw [obs_projectWord, obs_projectWord] at same
  have at_i := congrFun same i
  simpa [restrictW, hi] using at_i

lemma projectWord_comb (rows : List Nat) (op : Bool) (a b : W) :
    projectWord rows (word op a b) = word op (projectWord rows a) (projectWord rows b) := by
  apply obs_inj
  rw [obs_projectWord, obs_word, obs_word, obs_projectWord, obs_projectWord]
  cases op <;> rfl

lemma better_projectWord_iff {rows : List Nat} (surj : Function.Surjective (pickRow rows))
    {T a z : W} :
    better (projectWord rows T) (projectWord rows a) (projectWord rows z) = true ↔
      better T a z = true := by
  constructor
  · intro good
    apply better_complete
    intro r eq
    obtain ⟨i, hi⟩ := surj r
    have h := better_sound good
    rw [obs_projectWord, obs_projectWord, obs_projectWord] at h
    exact (by simpa [restrictW, hi] using h i (by simpa [restrictW, hi] using eq))
  · intro good
    apply better_complete
    rw [obs_projectWord, obs_projectWord, obs_projectWord]
    intro i eq
    exact better_sound good (pickRow rows i) eq

lemma projectWord_stock (rows : List Nat) (roots av : Finset W) :
    (stock roots av).image (projectWord rows) =
      stock (roots.image (projectWord rows)) (av.image (projectWord rows)) := by
  simp only [stock, Finset.image_insert, Finset.image_union]
  rw [projectWord_zero]
  change insert (0 : W) (insert (projectWord rows ones) _) = insert (0 : W) (insert ones _)
  rw [projectWord_ones]

lemma fresh_projectWord {rows : List Nat} (surj : Function.Surjective (pickRow rows))
    {T roots av z} (fresh : Fresh T roots av z) :
    Fresh (projectWord rows T) (roots.image (projectWord rows))
      (av.image (projectWord rows)) (projectWord rows z) := by
  intro u hm
  rw [← projectWord_stock] at hm
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
  have bad := fresh x hx
  cases hb : better (projectWord rows T) (projectWord rows x) (projectWord rows z)
  · rfl
  · have ht := (better_projectWord_iff surj).mp hb
    rw [bad] at ht
    contradiction

theorem live_projectWord {rows : List Nat} (surj : Function.Surjective (pickRow rows))
    {T roots t S} (live : Live T roots t S) :
    Live (projectWord rows T) (roots.image (projectWord rows)) t (S.image (projectWord rows)) := by
  induction live with
  | done => simpa using Live.done (T:=projectWord rows T) (roots:=roots.image (projectWord rows))
  | @join s rest a b op ne fresh tail ih =>
    have separated : projectWord rows a ≠ projectWord rows b :=
      fun e => ne (projectWord_injective surj e)
    have hf := fresh_projectWord surj fresh
    simp only [Finset.image_insert, projectWord_comb] at hf ih ⊢
    exact Live.join separated hf ih

lemma toFinset_map (e : W → W) (ws : List W) :
    (ws.map e).toFinset = ws.toFinset.image e := by
  ext x
  simp [Finset.mem_image, List.mem_map]

def autValid (T : W) (raw : List W) (rows : List Nat) (e : W → W) : Bool :=
  rowPermCheck rows && e T == T && decide ((raw.map e).toFinset = raw.toFinset)

theorem dead_pullback {T : W} {raw : List W} {rows : List Nat} {e : W → W}
    (sem : ∀ w, e w = projectWord rows w)
    (valid : autValid T raw rows e = true) {cap : Nat} {ws : List W}
    (dead : Dead T raw cap (ws.map e)) :
    Dead T raw cap ws := by
  simp only [autValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at valid
  obtain ⟨⟨permutation, tFix⟩, rawFix⟩ := valid
  intro t ht live
  have mapped := live_projectWord (pickRow_surj permutation) live
  have eqFun : e = projectWord rows := funext sem
  rw [← eqFun, tFix, ← toFinset_map, rawFix, ← toFinset_map] at mapped
  exact dead t ht mapped

structure ShiftBlock where
  mask : W
  left : Bool
  amount : Nat

def blockWord (b : ShiftBlock) (w : W) : W :=
  (if b.left then w <<< b.amount else w >>> b.amount) &&& b.mask

def renameBlocks (blocks : List ShiftBlock) (w : W) : W :=
  match blocks with
  | [] => 0
  | b :: bs => blockWord b w ||| renameBlocks bs w

def blockSource (b : ShiftBlock) (i : Nat) : Option Nat :=
  if b.mask.getLsbD i then
    if b.left then
      if b.amount ≤ i then some (i - b.amount) else none
    else some (b.amount + i)
  else none

def blockGoodAt (r src : Nat) (b : ShiftBlock) : Bool :=
  match blockSource b r with
  | none => true
  | some i => i == src

def blockHasAt (r : Nat) (b : ShiftBlock) : Bool := (blockSource b r).isSome

def blocksValid (rows : List Nat) (blocks : List ShiftBlock) : Bool :=
  (List.finRange 25).all (fun r =>
    blocks.any (blockHasAt r.val) && blocks.all (blockGoodAt r.val (pickRow rows r).val))

lemma blockBit (b : ShiftBlock) (w : W) (r : Row) :
    (blockWord b w).getLsbD r.val = ((blockSource b r.val).map w.getLsbD).getD false := by
  cases hm : b.mask.getLsbD r.val
  · simp only [blockWord, blockSource, BitVec.getLsbD_and, hm, Bool.and_false,
      Bool.false_eq_true, ite_false, Option.map_none, Option.getD_none]
  · cases hl : b.left
    · simp only [blockWord, blockSource, BitVec.getLsbD_and, hm, Bool.and_true, hl,
        Bool.false_eq_true, ite_false, ite_true, BitVec.getLsbD_ushiftRight,
        Option.map_some, Option.getD_some]
    · by_cases h : b.amount ≤ r.val
      · have hn : ¬r.val < b.amount := by omega
        simp only [blockWord, blockSource, BitVec.getLsbD_and, hm, Bool.and_true, hl,
          ite_true, ite_eq_left h, BitVec.getLsbD_shiftLeft, r.isLt, hn, decide_true,
          decide_false, Bool.not_false, Bool.true_and, Option.map_some, Option.getD_some]
      · have hn : r.val < b.amount := by omega
        simp only [blockWord, blockSource, BitVec.getLsbD_and, hm, Bool.and_true, hl,
          ite_true, ite_eq_right h, BitVec.getLsbD_shiftLeft, r.isLt, hn, decide_true,
          Bool.not_true, Bool.true_and, Bool.false_and, Option.map_none, Option.getD_none]

lemma blocksBit (blocks : List ShiftBlock) (w : W) (r : Row) (src : Nat)
    (good : blocks.all (blockGoodAt r.val src) = true) :
    (renameBlocks blocks w).getLsbD r.val =
      (blocks.any (blockHasAt r.val) && w.getLsbD src) := by
  induction blocks with
  | nil => simp [renameBlocks]
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at good
    simp only [renameBlocks, BitVec.getLsbD_or, List.any_cons]
    rw [blockBit, ih good.2]
    cases h : blockSource b r.val with
    | none => simp [blockHasAt, h]
    | some i =>
      have eq : i = src := by
        simpa [blockGoodAt, h] using good.1
      subst i
      cases hw : w.getLsbD src <;> simp [blockHasAt, h, hw]

theorem renameBlocks_eq_projectWord {rows : List Nat} {blocks : List ShiftBlock}
    (valid : blocksValid rows blocks = true) (w : W) :
    renameBlocks blocks w = projectWord rows w := by
  apply obs_inj
  funext r
  have h := List.all_eq_true.mp valid r (by simp)
  simp only [Bool.and_eq_true] at h
  have bits := blocksBit blocks w r (pickRow rows r).val h.2
  rw [obs_projectWord]
  change (renameBlocks blocks w).getLsbD r.val = w.getLsbD (pickRow rows r).val
  simpa [h.1] using bits

theorem dead_blocks {T : W} {raw : List W} {rows : List Nat} {blocks : List ShiftBlock}
    (validBlocks : blocksValid rows blocks = true)
    (valid : autValid T raw rows (renameBlocks blocks) = true)
    {cap : Nat} {ws : List W} (dead : Dead T raw cap (ws.map (renameBlocks blocks))) :
    Dead T raw cap ws :=
  dead_pullback (renameBlocks_eq_projectWord validBlocks) valid dead

end MonoAuto64141

namespace MonoFront64141
open MonoSlice64141 MonoDirect64141 MonoAuto64141
structure Anchor where
  rows : List Nat
  mask : W
  child : W
  roots : List W
  lifts : List W
  L : Nat
  low : Lower roots child L

def codes (width : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,v => (v % 2^width) :: codes width n (v / 2^width)
def decodeProg (n p : Nat) : Prefix :=
  (codes 11 n p).map fun z => (z%2==1,z/2%32,z/64)
def makePool (T : W) (a : Anchor) (n p : Nat) : Annotated :=
  let g := decodeProg n p
  let bank := prefixBank a.roots g
  ⟨⟨⟨a.rows,a.child,a.roots,g,bank,a.L⟩,T,a.mask,bank.zip (prefixBank a.lifts g)⟩,a.low⟩
def mkPlan (w : List W) (pairs : List (Row × Row)) (pools : List Nat)
    (l r : MapTree PlanNode) : MapTree PlanNode :=
  .node (stateHash w) ⟨w,pairs,pools⟩ l r

structure Action (T : W) (raw : List W) where
  rows : List Nat
  blocks : List ShiftBlock
  checked : blocksValid rows blocks=true
  fixes : autValid T raw rows (renameBlocks blocks)=true
def symJudge {T raw} (acts : List (Action T raw)) (tab : MapTree PlanNode) (ws : List W) :=
  memberTest tab ws || acts.any (fun a => memberTest tab (ws.map (renameBlocks a.blocks)))
theorem symValid {T raw k} {acts : List (Action T raw)} {tab} (cons : Consistent T raw k tab) :
    Valid T raw k (symJudge acts tab) := by
  apply or_valid (table_valid cons)
  intro ws nd hit
  obtain ⟨act,_,h⟩ := List.any_eq_true.mp hit
  apply dead_blocks act.checked act.fixes
  unfold memberTest at h
  split at h
  · contradiction
  next node e =>
    have same := of_decide_eq_true h
    intro t le live
    exact MapTree.member (p:=fun n : PlanNode => Dead T raw k n.ws) cons e t le (same ▸ live)
def decodePairs (pairs : List (Row × Row)) (v : Nat) :=
  (pairs.zipIdx.filter (fun p => v.testBit p.2)).map Prod.fst
theorem root_plan {T raw k} {acts : List (Action T raw)} {tab db} (n : Consistent T raw k tab) (p : poolDBValid T db)
    (node : PlanNode) (nd : raw.Nodup) (nz : T≠0) (no : T≠BitVec.allOnes 25)
    (check : rootCheck raw (fun ws => widthTest k ws || known db T k (symJudge acts tab) node ws)=true) :
    Lower raw T (k+1) :=
  root_lower nd nz no check (or_valid width_valid (known_valid (symValid n) p node))
end MonoFront64141

namespace MonoFront64141
open MonoAuto64141 MonoDirect64141 MonoSlice64141
def children (T : W) (raw : List W) (k : Nat) (ws : List W) : List (List W) :=
  (pairs ws).flatMap fun (a,b,r) =>
    [false,true].flatMap fun op =>
      let w := word op a b
      if canGate T raw ws w then
        ((keepChoices a b r).filter (fun l => decide (l.length ≤ k))).map (w :: ·)
      else []
theorem next_of_children {T raw k ws f} (notOut : !(ws.contains T)=true)
    (h : (children T raw k ws).all f=true) : nextOK T raw k ws f=true := by
  unfold nextOK
  rw [Bool.and_eq_true]
  refine ⟨notOut,List.all_eq_true.mpr ?_⟩
  rintro ⟨a,b,rest⟩ hp
  apply List.all_eq_true.mpr
  intro op ho
  by_cases ok : canGate T raw ws (word op a b)=true
  · simp only [ok,Bool.not_true,Bool.false_or]
    apply List.all_eq_true.mpr
    intro kept hk
    by_cases fits : kept.length ≤ k
    · apply Bool.or_eq_true_iff.mpr; right
      apply List.all_eq_true.mp h
      unfold children
      exact List.mem_flatMap.mpr ⟨_,hp,List.mem_flatMap.mpr ⟨_,ho,by
        simp only [ok,ite_true,List.mem_map,List.mem_filter]
        exact ⟨_,⟨hk,decide_eq_true fits⟩,rfl⟩⟩⟩
    · simp [show k+1 < kept.length+1 by omega]
  · simp [Bool.eq_false_iff.mpr ok]

theorem member_dead {T raw k tab ws} (c : Consistent T raw k tab)
    (hit : memberTest tab ws=true) : Dead T raw k ws := by
  unfold memberTest at hit
  split at hit
  · contradiction
  next n e =>
    have same:=of_decide_eq_true hit
    intro t le live
    exact MapTree.member (p:=fun z : PlanNode => Dead T raw k z.ws) c e t le (same ▸ live)
def oneAct {T raw} (acts : List (Action T raw)) (tab : MapTree PlanNode) (s : Nat) (ws : List W) :=
  match s with
  | 0 => memberTest tab ws
  | i+1 => match acts[i]? with
    | none => false
    | some a => memberTest tab (ws.map (renameBlocks a.blocks))
theorem oneAct_valid {T raw k} {acts : List (Action T raw)} {tab s}
    (c : Consistent T raw k tab) : Valid T raw k (oneAct acts tab s) := by
  intro ws nd hit
  cases s with
  | zero => exact member_dead c hit
  | succ i =>
    simp only [oneAct] at hit
    split at hit
    · contradiction
    next a h => exact dead_blocks a.checked a.fixes (member_dead c hit)
def reason {T raw} (acts : List (Action T raw)) (tab : MapTree PlanNode) (db : MapTree Annotated)
    (k c : Nat) (ws : List W) : Bool :=
  if c < 625 then counter T ⟨c/25%25,Nat.mod_lt _ (by decide)⟩ ⟨c%25,Nat.mod_lt _ (by decide)⟩ ws
  else if c<640 then oneAct acts tab (c-625) ws
  else usePool db k (c-640) ws
theorem reason_valid {T raw k} {acts : List (Action T raw)} {tab db}
    (ct : Consistent T raw k tab) (pd : poolDBValid T db) (c) :
    Valid T raw k (reason acts tab db k c) := by
  unfold reason
  by_cases hc : c < 625
  · simp only [hc,ite_true]
    exact fun _ _ yes => counter_dead yes
  · simp only [hc,ite_false]
    by_cases ha : c < 640
    · simpa only [ha,ite_true] using (oneAct_valid (acts:=acts) (s:=c-625) ct)
    · simpa only [ha,ite_false] using (usePool_valid (raw:=raw) (k:=k) (id:=c-640) pd)

def replay (f : Nat → List W → Bool) (reasons : List Nat) (base : Nat) : List (List W) → Nat → Bool
  | [],_ => true
  | ws :: tail,hints =>
    f (reasons.getD (hints % base) 0) ws && replay f reasons base tail (hints / base)
def hintStep {T raw} (acts : List (Action T raw)) (tab : MapTree PlanNode) (db : MapTree Annotated)
    (k : Nat) (ws : List W) (rs : List Nat) (base hints : Nat) :=
  decide ws.Nodup && !(ws.contains T) && replay (reason acts tab db k) rs base (children T raw k ws) hints
theorem hintDead {T raw k} {acts : List (Action T raw)} {tab db ws rs b hints}
    (ct : Consistent T raw k tab) (pd : poolDBValid T db)
    (ok : hintStep acts tab db k ws rs b hints=true) : Dead T raw (k+1) ws := by
  simp only [hintStep,Bool.and_eq_true,decide_eq_true_eq] at ok
  let f := reason acts tab db k
  let check := fun s => rs.any (fun c => f c s) || f 0 s
  apply next_dead (check:=check) ok.1.1 (next_of_children ok.1.2 ?_)
  · intro s nd yes
    rcases Bool.or_eq_true_iff.mp yes with hit|hit
    · obtain ⟨c,_,hc⟩ := List.any_eq_true.mp hit
      exact reason_valid ct pd c _ nd hc
    · exact reason_valid ct pd 0 _ nd hit
  · apply List.all_eq_true.mpr
    intro s hs

    have pick {qs : List (List W)} {u} (v : replay f rs b qs u=true) :
        ∀ s∈qs, check s=true := by
      induction qs generalizing u with
      | nil => simp
      | cons w q ih =>
        simp only [replay,Bool.and_eq_true] at v
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hm
        · unfold check
          rw [List.getD_eq_getElem?_getD] at v
          cases he : rs[u%b]? with
          | none =>
            rw [he] at v
            exact Bool.or_eq_true_iff.mpr (Or.inr v.1)
          | some c =>
            rw [he] at v
            exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨c,List.mem_of_getElem? he,v.1⟩))
        · exact ih v.2 _ hm
    exact pick ok.2 _ hs
def routedTest {T raw} (acts : List (Action T raw)) (tab : MapTree PlanNode) (db : MapTree Annotated)
    (k : Nat) (node : PlanNode) (base hints : Nat) :=
  let rest := (children T raw k node.ws).filter fun s => !(failPair T node.pairs s)
  decide node.ws.Nodup && !(node.ws.contains T) && replay (reason acts tab db k) node.pools base rest hints

theorem routedDead {T raw k} {acts : List (Action T raw)} {tab db node b h}
    (ct : Consistent T raw k tab) (pd : poolDBValid T db)
    (ok : routedTest acts tab db k node b h=true) : Dead T raw (k+1) node.ws := by
  simp only [routedTest,Bool.and_eq_true,decide_eq_true_eq] at ok
  let f := reason acts tab db k
  let sub := fun ws => node.pools.any (fun c => f c ws) || f 0 ws
  let check := fun ws => failPair T node.pairs ws || sub ws
  apply next_dead (check:=check) ok.1.1 (next_of_children ok.1.2 ?_)
  · apply or_valid failPair_sound
    intro s nd yes
    rcases Bool.or_eq_true_iff.mp yes with hit|hit
    · obtain ⟨c,_,hc⟩ := List.any_eq_true.mp hit
      exact reason_valid ct pd c _ nd hc
    · exact reason_valid ct pd 0 _ nd hit
  · apply List.all_eq_true.mpr
    intro s hs
    unfold check
    by_cases cut : failPair T node.pairs s=true
    · simp [cut]
    apply Bool.or_eq_true_iff.mpr; right
    have hr : s ∈ (children T raw k node.ws).filter (fun w => !(failPair T node.pairs w)) := List.mem_filter.mpr ⟨hs,by simp [cut]⟩
    have pick {qs : List (List W)} {u} (v : replay f node.pools b qs u=true) :
        ∀ s∈qs, sub s=true := by
      induction qs generalizing u with
      | nil => simp
      | cons w q ih =>
        simp only [replay,Bool.and_eq_true] at v
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hm
        · unfold sub
          rw [List.getD_eq_getElem?_getD] at v
          cases he : node.pools[u%b]? with
          | none =>
            rw [he] at v
            exact Bool.or_eq_true_iff.mpr (Or.inr v.1)
          | some c =>
            rw [he] at v
            exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨c,List.mem_of_getElem? he,v.1⟩))
        · exact ih v.2 _ hm
    exact pick ok.2 _ hr

def routedNode {T raw} (acts : List (Action T raw)) (tab : MapTree PlanNode) (db : MapTree Annotated)
    (k : Nat) (node : PlanNode) :=
  match node.pools with
  | base :: hints :: reasons => routedTest acts tab db k {node with pools:=reasons} base hints
  | _ => false
theorem routedLevel {T raw k} {acts : List (Action T raw)} {prev db tab} (ct : Consistent T raw k prev)
    (pd : poolDBValid T db) (ok : tab.all (routedNode acts prev db k)=true) : Consistent T raw (k+1) tab := by
  apply MapTree.map_valid (l:=tab) ok
  intro n hit
  unfold routedNode at hit
  split at hit
  next base hints reasons h => exact routedDead (node:={n with pools:=reasons}) ct pd hit
  next => contradiction
end MonoFront64141

namespace MonoFront64141
open MonoDirect64141

abbrev PairDecoder := Nat → List (Row × Row)

def packTake (width v : Nat) : Nat := v % (2^width)
def packDrop (width v : Nat) : Nat := v / (2^width)

def planRead (words : Array W) (pairs : PairDecoder) (wb pb ib v : Nat) : PlanNode × Nat :=
  let nw := packTake 4 v
  let v := packDrop 4 v
  let ids := codes wb nw v
  let v := packDrop (wb*nw) v
  let hits := pairs (packTake pb v)
  let v := packDrop pb v
  let ni := packTake 5 v
  let v := packDrop 5 v
  let pools := codes ib ni v
  (⟨ids.map (fun i => words[i]?.getD 0),hits,pools⟩, packDrop (ib*ni) v)

def emptyAnchor : Anchor :=
  ⟨[],0,0,[],[],0,fun p _ _ _ => Nat.zero_le p⟩

def poolRead (T : W) (anchors : Array Anchor) (ab v : Nat) : Annotated × Nat :=
  let a := anchors[packTake ab v]?.getD emptyAnchor
  let v := packDrop ab v
  let n := packTake 3 v
  let v := packDrop 3 v
  let p := packTake (11*n) v
  (makePool T a n p,packDrop (11*n) v)

def indexedBalanced {α : Type} (key : Nat → α → Nat) (read : Nat → α) :
    Nat → Nat → Nat → MapTree α
  | 0, _, _ => .nil
  | fuel+1, first, n =>
    if n=0 then .nil else
      let left := n/2
      let mid := first+left
      let x := read mid
      .node (key mid x) x (indexedBalanced key read fuel first left)
        (indexedBalanced key read fuel (mid+1) (n-left-1))

def planChunk (words : Array W) (pairs : PairDecoder) (wb pb ib stride n v : Nat) : MapTree PlanNode :=
  indexedBalanced (fun _ x => stateHash x.ws)
    (fun i => (planRead words pairs wb pb ib (packTake stride (packDrop (stride*i) v))).1) n 0 n

def poolChunk (T : W) (anchors : Array Anchor) (ab first stride n v : Nat) : MapTree Annotated :=
  indexedBalanced (fun i _ => first+i)
    (fun i => (poolRead T anchors ab (packTake stride (packDrop (stride*i) v))).1) n 0 n

def planBranch (v : PlanNode) (l r : MapTree PlanNode) : MapTree PlanNode :=
  .node (stateHash v.ws) v l r

theorem poolChunkOk {T tab} (ok : tab.all (fun p => validDirectPool T p.item) = true) :
    poolDBValid T tab :=
  MapTree.map_valid (l:=tab) (p:=fun z => validDirectPool T z.item)
    (q:=fun z => validDirectPool T z.item=true) ok (fun _ h => h)

theorem planBranchOk {T raw k db next v l r}
    (n : Valid T raw k next) (p : poolDBValid T db)
    (check : stepTest db T raw k next v = true)
    (lo : Consistent T raw (k+1) l) (hi : Consistent T raw (k+1) r) :
    Consistent T raw (k+1) (planBranch v l r) :=
  ⟨(level_sound (T:=T) (raw:=raw) (k:=k) (db:=db) (next:=next) (tab:=planBranch v .nil .nil) n p
    (by simpa [planBranch, MapTree.all] using check)).1,lo,hi⟩

def hintPlanRead (words : Array W) (pairs : PairDecoder) (wb pb ib v : Nat) : PlanNode :=
  let nw := packTake 4 v
  let v := packDrop 4 v
  let ids := codes wb nw v
  let v := packDrop (wb*nw) v
  let hits := pairs (packTake pb v)
  let v := packDrop pb v
  let width := packTake 4 v
  let v := packDrop 4 v
  let n := packTake 10 v
  let v := packDrop 10 v
  let digits := packTake n v
  let v := packDrop n v
  let nr := packTake 5 v
  let v := packDrop 5 v
  ⟨ids.map (fun i => words[i]?.getD 0),hits,2^width :: digits :: codes ib nr v⟩

def hintPlanChunk (words : Array W) (pairs : PairDecoder) (wb pb ib ow offsets n v : Nat) :
    MapTree PlanNode :=
  indexedBalanced (fun _ x => stateHash x.ws)
    (fun i =>
      let offset := packTake ow (packDrop (ow*i) offsets)
      hintPlanRead words pairs wb pb ib (packDrop offset v)) n 0 n

theorem hintBranchOk {T : W} {raw : List W} {k : Nat} {acts : List (Action T raw)}
    {prev : MapTree PlanNode} {db : MapTree Annotated} {v : PlanNode} {l r : MapTree PlanNode}
    (ct : Consistent T raw k prev) (pd : poolDBValid T db)
    (check : routedNode acts prev db k v = true)
    (lo : Consistent T raw (k+1) l) (hi : Consistent T raw (k+1) r) :
    Consistent T raw (k+1) (planBranch v l r) :=
  ⟨(routedLevel (T:=T) (raw:=raw) (k:=k) (acts:=acts) (prev:=prev) (db:=db)
    (tab:=planBranch v .nil .nil) ct pd
    (by simpa [planBranch, MapTree.all] using check)).1,lo,hi⟩

end MonoFront64141

namespace MonoFront64141
open MonoSlice64141 MonoDirect64141 MonoAuto64141
def anchorTest (T : W) (a : Anchor) :=
  a.rows.length == 25 && projectWord a.rows T == a.child && !constWord a.child &&
  projectWord a.rows a.mask == ones && a.lifts.map (projectWord a.rows) == a.roots
theorem proj_getD (rows : List Nat) (bank : List W) (j : Nat) :
    projectWord rows (bank.getD j 0) = (bank.map (projectWord rows)).getD j 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases h : bank[j]? with
  | none => exact projectWord_zero rows
  | some _ => rfl
theorem proj_bank (rows : List Nat) (g : Prefix) (bank : List W) :
    (prefixBank bank g).map (projectWord rows) = prefixBank (bank.map (projectWord rows)) g := by
  induction g generalizing bank with
  | nil => rfl
  | cons h t ih =>
    rw [prefixBank,prefixBank,ih,List.map_cons]
    simp only [prefixGate,projectWord_comb,proj_getD]
theorem zip_lift_pass (T : W) (a : Anchor) (n p : Nat) (ha : anchorTest T a=true) :
    validDirectPool T (makePool T a n p).item=true := by
  simp only [anchorTest,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ha
  obtain ⟨⟨⟨⟨hlen,ht⟩,nc⟩,hm⟩,roots⟩ := ha
  let prog := decodeProg n p
  let parentBank := prefixBank a.lifts prog
  let childBank := prefixBank a.roots prog
  have eq : parentBank.map (projectWord a.rows)=childBank := by
    dsimp [parentBank, childBank]; rw [proj_bank,roots]
  simp only [validDirectPool,validPool,makePool,hlen,ht,nc,hm,beq_self_eq_true,Bool.not_false,
    Bool.and_self,Bool.true_and]
  apply List.all_eq_true.mpr
  intro x hx
  change x ∈ childBank.zip parentBank at hx
  rw [←eq] at hx
  have pair {xs : List W} {v : W × W} (h : v∈(xs.map (projectWord a.rows)).zip xs) :
      v.1=projectWord a.rows v.2 ∧ v.2∈xs := by
    induction xs with
    | nil => simp at h
    | cons w l ih =>
      simp only [List.map_cons,List.zip_cons_cons,List.mem_cons] at h
      rcases h with rfl | mem
      · exact ⟨rfl,by simp⟩
      · exact ⟨(ih mem).1,List.mem_cons_of_mem _ (ih mem).2⟩
  obtain ⟨same,mem⟩ := pair hx
  have avail : x.1 ∈ childBank := by rw [←eq,same];exact List.mem_map_of_mem mem
  change (numAvail childBank x.1 && better a.child x.1 (projectWord a.rows x.2))=true
  rw [←same,better_self]
  simp [numAvail,avail]

def anchorsPass (T : W) (anchors : Array Anchor) (ab : Nat) :=
  (List.range (2^ab)).all (fun i => anchorTest T (anchors[i]?.getD emptyAnchor))
theorem readPass {T anchors ab} (h : anchorsPass T anchors ab=true) (v) :
    validDirectPool T (poolRead T anchors ab v).1.item=true := by
  apply zip_lift_pass
  apply List.all_eq_true.mp h
  apply List.mem_range.mpr
  exact Nat.mod_lt _ (by positivity)
theorem balanced_every {α : Type} (key : Nat → α → Nat) (read : Nat → α) (p : α → Prop)
    (ok : ∀ i, p (read i)) (fuel first n : Nat) : (indexedBalanced key read fuel first n).Every p := by
  induction fuel generalizing first n with
  | zero => trivial
  | succ k ih =>
    rw [indexedBalanced]
    split
    · trivial
    · exact ⟨ok _,ih _ _,ih _ _⟩
theorem packed_db_ok {T anchors ab} (h : anchorsPass T anchors ab=true) (first stride n v : Nat) :
    poolDBValid T (poolChunk T anchors ab first stride n v) := by
  unfold poolChunk poolDBValid
  apply balanced_every
  intro i
  exact readPass h _
end MonoFront64141

namespace MonoFront64141
open MonoSlice64141 MonoAuto64141
theorem single_member {α : Type} {ws : List α} {w : α} {r : List α} (h : (w,r)∈singles ws) : w∈ws := by
  induction ws generalizing r with
  | nil => simp [singles] at h
  | cons x xs ih =>
    simp only [singles,List.mem_cons,List.mem_map] at h
    rcases h with eq|⟨⟨b,rs⟩,hm,eq⟩
    · cases eq; simp
    · cases eq; exact List.mem_cons_of_mem _ (ih hm)
theorem pair_members {α : Type} {ws : List α} {a b : α} {r : List α}
    (h : (a,b,r)∈pairs ws) : a∈ws ∧ b∈ws := by
  induction ws generalizing r with
  | nil => simp [pairs] at h
  | cons w ws ih =>
    simp only [pairs,List.mem_append,List.mem_map] at h
    rcases h with ⟨⟨y,s⟩,hm,eq⟩|⟨⟨x,y,s⟩,hm,eq⟩
    · cases eq; exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ (single_member hm)⟩
    · cases eq; have e:=ih hm; exact ⟨List.mem_cons_of_mem _ e.1,List.mem_cons_of_mem _ e.2⟩
def gateBucket (z : W) := (z.toNat ^^^ (z.toNat >>> 7) ^^^ (z.toNat >>> 16))%64
def quickGate (T : W) (raw ws : List W) (exceptions : Nat) (a b z : W) :=
  !(better T 0 z || better T (BitVec.allOnes 25) z || better T a z || better T b z) &&
    (!exceptions.testBit (gateBucket z) || canGate T raw ws z)
theorem quickGate_yes {T raw ws a b z e} (ha : a∈ws) (hb : b∈ws)
    (ok : canGate T raw ws z=true) : quickGate T raw ws e a b z=true := by
  have seen : ∀ w∈(0::BitVec.allOnes 25::raw++ws), better T w z=false := by
    have off : ((0::BitVec.allOnes 25::raw++ws).any (fun u => better T u z))=false := by
      simpa only [canGate,Bool.not_eq_true'] using ok
    intro w hw
    exact Bool.eq_false_iff.mpr (List.any_eq_false.mp off w hw)
  simp only [quickGate,seen _ (List.mem_cons_self),seen _ (List.mem_cons_of_mem _ List.mem_cons_self),
    seen a (by simp [ha]),seen b (by simp [hb]),ok,Bool.or_false,Bool.false_or,Bool.not_false,
    Bool.or_true,Bool.and_self]
def quickChildren (T : W) (raw : List W) (k : Nat) (ws : List W) (exceptions : Nat) : List (List W) :=
  (pairs ws).flatMap fun (a,b,r) =>
    [false,true].flatMap fun op =>
      let w := word op a b
      if quickGate T raw ws exceptions a b w then
        ((keepChoices a b r).filter (fun l => decide (l.length ≤ k))).map (w :: ·)
      else []
theorem children_under {T raw k ws e} : ∀ s∈children T raw k ws, s∈quickChildren T raw k ws e := by
  intro s hs
  obtain ⟨⟨a,b,r⟩,hab,sub⟩:=List.mem_flatMap.mp hs
  obtain ⟨op,hop,hit⟩:=List.mem_flatMap.mp sub
  apply List.mem_flatMap.mpr
  refine ⟨(a,b,r),hab,List.mem_flatMap.mpr ⟨op,hop,?_⟩⟩
  by_cases go : canGate T raw ws (word op a b)=true
  · have good:=quickGate_yes (e:=e) (pair_members hab).1 (pair_members hab).2 go
    simpa only [good,ite_true] using (by simpa only [go,ite_true] using hit :
      s∈((keepChoices a b r).filter (fun l => decide (l.length ≤ k))).map (word op a b :: ·))
  · simp [go] at hit
end MonoFront64141

namespace MonoFront64141
open MonoSlice64141 MonoAuto64141
def fastRoutedTest {T raw} (acts : List (Action T raw)) (tab : MapTree PlanNode) (db : MapTree Annotated)
    (k : Nat) (node : PlanNode) (exceptions base hints : Nat) :=
  let rest := (quickChildren T raw k node.ws exceptions).filter fun s => !(failPair T node.pairs s)
  decide node.ws.Nodup && !(node.ws.contains T) && replay (reason acts tab db k) node.pools base rest hints

theorem fastRoutedDead {T raw k} {acts : List (Action T raw)} {tab db node e b h}
    (ct : Consistent T raw k tab) (pd : poolDBValid T db)
    (ok : fastRoutedTest acts tab db k node e b h=true) : Dead T raw (k+1) node.ws := by
  simp only [fastRoutedTest,Bool.and_eq_true,decide_eq_true_eq] at ok
  let f := reason acts tab db k
  let sub := fun ws => node.pools.any (fun c => f c ws) || f 0 ws
  let check := fun ws => failPair T node.pairs ws || sub ws
  apply next_dead (check:=check) ok.1.1 (next_of_children ok.1.2 ?_)
  · apply or_valid failPair_sound
    intro s nd yes
    rcases Bool.or_eq_true_iff.mp yes with hit|hit
    · obtain ⟨c,_,hc⟩ := List.any_eq_true.mp hit
      exact reason_valid ct pd c _ nd hc
    · exact reason_valid ct pd 0 _ nd hit
  · apply List.all_eq_true.mpr
    intro s hs
    unfold check
    by_cases cut : failPair T node.pairs s=true
    · simp [cut]
    apply Bool.or_eq_true_iff.mpr; right
    have hr : s ∈ (quickChildren T raw k node.ws e).filter (fun w => !(failPair T node.pairs w)) := List.mem_filter.mpr ⟨children_under s hs,by simp [cut]⟩
    have pick {qs : List (List W)} {u} (v : replay f node.pools b qs u=true) :
        ∀ s∈qs, sub s=true := by
      induction qs generalizing u with
      | nil => simp
      | cons w q ih =>
        simp only [replay,Bool.and_eq_true] at v
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hm
        · unfold sub
          rw [List.getD_eq_getElem?_getD] at v
          cases he : node.pools[u%b]? with
          | none =>
            rw [he] at v
            exact Bool.or_eq_true_iff.mpr (Or.inr v.1)
          | some c =>
            rw [he] at v
            exact Bool.or_eq_true_iff.mpr (Or.inl (List.any_eq_true.mpr ⟨c,List.mem_of_getElem? he,v.1⟩))
        · exact ih v.2 _ hm
    exact pick ok.2 _ hr

end MonoFront64141

namespace MonoGurvich64141

open MonoContract64141
open MonoSlice64141 (live_to_run)
open MonoFront64141 (W obs obs_inj Dead)

theorem run_width {g t ws} (h : Run g t ws) : ws.length ≤ t+1 := by
  induction t generalizing ws with
  | zero =>
    simpa using h.length_eq.symm.le
  | succ t ih =>
    obtain ⟨op, ka, kb, a, b, rest, pm, tail⟩ := h
    have ht := ih tail
    have hp := pm.length_eq
    cases ka <;> cases kb <;> simp [kept] at ht hp ⊢ <;> omega

inductive Form where
  | leaf (w : Wire)
  | join (op : Bool) (a b : Form)
def Form.eval : Form → Wire
  | .leaf w => w
  | .join op a b => comb op a.eval b.eval
def Form.leaves : Form → List Wire
  | .leaf w => [w]
  | .join _ a b => a.leaves ++ b.leaves

theorem pull_order {α β : Type} (f : α → β) {orig : List α} {xs : List β}
    (pm : (orig.map f).Perm xs) : ∃ o : List α, o.map f=xs ∧ o.Perm orig := by
  classical
  induction xs generalizing orig with
  | nil =>
    have e : orig=[] := by have h := pm.length_eq; simpa using h
    subst orig; exact ⟨[],rfl,List.Perm.refl _⟩
  | cons x xs ih =>
    have hx := pm.mem_iff.mpr (List.mem_cons_self : x∈x::xs)
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have del := List.perm_cons_erase hz
    obtain ⟨o,ho,hp⟩ := ih (List.Perm.cons_inv ((del.map f).symm.trans pm))
    exact ⟨z::o,by simp [ho],(hp.cons _).trans del.symm⟩

theorem forest_form {g t ws} (run : Run g t ws) (tight : t+1=ws.length)
    {bank : List Form} (order : (bank.map Form.eval).Perm ws) :
    ∃ form : Form, form.eval=g ∧ form.leaves.Perm (bank.flatMap Form.leaves) := by
  induction t generalizing ws bank with
  | zero =>
    obtain ⟨bs,he,p⟩ := pull_order _ (order.trans run.symm)
    cases bs with
    | nil => simp at he
    | cons b bs =>
      simp only [List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at he
      obtain ⟨val,rfl⟩ := he
      refine ⟨b,val,?_⟩
      simpa using (p.flatMap (f:=Form.leaves) (g:=Form.leaves) fun _ _ => List.Perm.refl _)
  | succ t ih =>
    obtain ⟨op,ka,kb,a,b,rest,pm,tail⟩ := run
    have hw := run_width tail; have hp := pm.length_eq
    have kat : ka=false := by cases ka <;> cases kb <;> simp_all [kept] <;> omega
    have kbt : kb=false := by cases ka <;> cases kb <;> simp_all [kept] <;> omega
    subst ka; subst kb; simp only [kept,Bool.false_eq_true,ite_false] at tail
    obtain ⟨bs,hbs,hbank⟩ := pull_order Form.eval (order.trans pm.symm)
    cases bs with
    | nil => simp at hbs
    | cons A post =>
      cases post with
      | nil => simp at hbs
      | cons B post =>
        simp only [List.map_cons,List.cons.injEq] at hbs
        obtain ⟨rfl,rfl,rfl⟩ := hbs
        let node := Form.join op A B
        obtain ⟨tree,eg,ep⟩ := ih tail (by simp at hp ⊢; omega)
          (bank:=node::post) (List.Perm.refl _)
        refine ⟨tree,eg,ep.trans ?_⟩
        have h := hbank.flatMap (f:=Form.leaves) (g:=Form.leaves) (fun _ _ => List.Perm.refl _)
        simpa [node,Form.leaves,List.append_assoc] using h

theorem tight_form {g t ws} (run : Run g t ws) (tight : t+1=ws.length) :
    ∃ f : Form, f.eval=g ∧ f.leaves.Perm ws := by
  have h : ((ws.map Form.leaf).map Form.eval).Perm ws := by
    simp [List.map_map,Function.comp_def,Form.eval]
  obtain ⟨f,he,hm⟩ := forest_form run tight h
  exact ⟨f,he,by simpa [List.flatMap_map,Function.comp_def,Form.leaves] using hm⟩

def Form.posCert : Form → Row → List Wire
  | .leaf w, _ => [w]
  | .join false a b, r => a.posCert r ++ b.posCert r
  | .join true a b, r => if a.eval r then a.posCert r else b.posCert r

def Form.negCert : Form → Row → List Wire
  | .leaf w, _ => [w]
  | .join false a b, r => if a.eval r then b.negCert r else a.negCert r
  | .join true a b, r => a.negCert r ++ b.negCert r

lemma posCert_leaves {f : Form} {r : Row} {w : Wire} (mem : w ∈ f.posCert r) :
    w ∈ f.leaves := by
  induction f with
  | leaf v => exact mem
  | join op a b ha hb =>
    rw [Form.leaves, List.mem_append]
    cases op
    · exact (List.mem_append.mp mem).imp ha hb
    · by_cases e : a.eval r = true
      · exact Or.inl (ha (by simpa only [Form.posCert, e, ite_true] using mem))
      · exact Or.inr (hb (by simpa only [Form.posCert, e, Bool.false_eq_true, ite_false] using mem))

lemma negCert_leaves {f : Form} {r : Row} {w : Wire} (mem : w ∈ f.negCert r) :
    w ∈ f.leaves := by
  induction f with
  | leaf v => exact mem
  | join op a b ha hb =>
    rw [Form.leaves, List.mem_append]
    cases op
    · by_cases e : a.eval r = true
      · exact Or.inr (hb (by simpa only [Form.negCert, e, ite_true] using mem))
      · exact Or.inl (ha (by simpa only [Form.negCert, e, Bool.false_eq_true, ite_false] using mem))
    · exact (List.mem_append.mp mem).imp ha hb

theorem pos_separator {f : Form} {p n : Row} (hp : f.eval p = true) (hn : f.eval n = false) :
    ∃ w ∈ f.posCert p, w p = true ∧ w n = false := by
  induction f with
  | leaf w => exact ⟨w, by simp [Form.posCert], hp, hn⟩
  | join op a b ha hb =>
    cases op
    · have hpt : a.eval p = true ∧ b.eval p = true := by simpa [Form.eval, comb] using hp
      by_cases e : a.eval n = false
      · obtain ⟨w,m,hp',hn'⟩ := ha hpt.1 e
        exact ⟨w, List.mem_append_left _ m, hp',hn'⟩
      · have ea : a.eval n = true := by cases v : a.eval n <;> simp_all
        have eb : b.eval n = false := by simpa [Form.eval, comb, ea] using hn
        obtain ⟨w,m,hp',hn'⟩ := hb hpt.2 eb
        exact ⟨w, List.mem_append_right _ m, hp', hn'⟩
    · have hnf : a.eval n = false ∧ b.eval n = false := by simpa [Form.eval, comb] using hn
      by_cases e : a.eval p = true
      · simpa only [Form.posCert, e, ite_true] using ha e hnf.1
      · have ea : a.eval p = false := by cases v : a.eval p <;> simp_all
        have eb : b.eval p = true := by simpa [Form.eval, comb, ea] using hp
        simpa only [Form.posCert, e, Bool.false_eq_true, ite_false] using hb eb hnf.2

theorem neg_separator {f : Form} {p n : Row} (hp : f.eval p = true) (hn : f.eval n = false) :
    ∃ w ∈ f.negCert n, w p = true ∧ w n = false := by
  induction f with
  | leaf w => exact ⟨w, by simp [Form.negCert], hp, hn⟩
  | join op a b ha hb =>
    cases op
    · have hpt : a.eval p = true ∧ b.eval p = true := by simpa [Form.eval, comb] using hp
      by_cases e : a.eval n = true
      · have eb : b.eval n = false := by simpa [Form.eval, comb, e] using hn
        simpa only [Form.negCert, e, ite_true] using hb hpt.2 eb
      · have ea : a.eval n = false := by cases v : a.eval n <;> simp_all
        simpa only [Form.negCert, e, Bool.false_eq_true, ite_false] using ha hpt.1 ea
    · have hnf : a.eval n = false ∧ b.eval n = false := by simpa [Form.eval, comb] using hn
      by_cases e : a.eval p = true
      · obtain ⟨w,m,hp',hn'⟩ := ha e hnf.1
        exact ⟨w, List.mem_append_left _ m, hp', hn'⟩
      · have ea : a.eval p = false := by cases v : a.eval p <;> simp_all
        have eb : b.eval p = true := by simpa [Form.eval, comb, ea] using hp
        obtain ⟨w,m,hp',hn'⟩ := hb eb hnf.2
        exact ⟨w, List.mem_append_right _ m, hp', hn'⟩

theorem certificates_intersect_once {f : Form} {p n : Row} {u v : Wire}
    (nd : f.leaves.Nodup) (up : u ∈ f.posCert p) (un : u ∈ f.negCert n)
    (vp : v ∈ f.posCert p) (vn : v ∈ f.negCert n) : u = v := by
  induction f with
  | leaf w => simp [Form.posCert] at up vp; exact up.trans vp.symm
  | join op a b ha hb =>
    obtain ⟨nda, ndb, sep⟩ := List.nodup_append.mp nd
    cases op
    · have up' : u ∈ a.posCert p ∨ u ∈ b.posCert p := List.mem_append.mp up
      have vp' : v ∈ a.posCert p ∨ v ∈ b.posCert p := List.mem_append.mp vp
      by_cases e : a.eval n = true
      · have un' : u ∈ b.negCert n := by simpa only [Form.negCert, e, ite_true] using un
        have vn' : v ∈ b.negCert n := by simpa only [Form.negCert, e, ite_true] using vn
        exact hb ndb (up'.resolve_left fun h => sep u (posCert_leaves h) u (negCert_leaves un') rfl)
          un' (vp'.resolve_left fun h => sep v (posCert_leaves h) v (negCert_leaves vn') rfl) vn'
      · have un' : u ∈ a.negCert n := by simpa only [Form.negCert, e, Bool.false_eq_true, ite_false] using un
        have vn' : v ∈ a.negCert n := by simpa only [Form.negCert, e, Bool.false_eq_true, ite_false] using vn
        exact ha nda (up'.resolve_right fun h => sep u (negCert_leaves un') u (posCert_leaves h) rfl)
          un' (vp'.resolve_right fun h => sep v (negCert_leaves vn') v (posCert_leaves h) rfl) vn'
    · have un' : u ∈ a.negCert n ∨ u ∈ b.negCert n := List.mem_append.mp un
      have vn' : v ∈ a.negCert n ∨ v ∈ b.negCert n := List.mem_append.mp vn
      by_cases e : a.eval p = true
      · have up' : u ∈ a.posCert p := by simpa only [Form.posCert, e, ite_true] using up
        have vp' : v ∈ a.posCert p := by simpa only [Form.posCert, e, ite_true] using vp
        exact ha nda up'
          (un'.resolve_right fun h => sep u (posCert_leaves up') u (negCert_leaves h) rfl)
          vp' (vn'.resolve_right fun h => sep v (posCert_leaves vp') v (negCert_leaves h) rfl)
      · have up' : u ∈ b.posCert p := by simpa only [Form.posCert, e, Bool.false_eq_true, ite_false] using up
        have vp' : v ∈ b.posCert p := by simpa only [Form.posCert, e, Bool.false_eq_true, ite_false] using vp
        exact hb ndb up'
          (un'.resolve_left fun h => sep u (negCert_leaves h) u (posCert_leaves up') rfl)
          vp' (vn'.resolve_left fun h => sep v (negCert_leaves h) v (posCert_leaves vp') rfl)

structure Hint where
  i : Nat
  j : Nat
  p : Row
  n : Row
  pi : Row
  pj : Row
  ni : Row
  nj : Row

def uniqueDiff (ws : List W) (a : W) (p n : Row) : Bool :=
  (obs a p && !obs a n) && ws.all (fun w => !(obs w p && !obs w n) || w == a)

lemma uniqueDiff_eq {ws : List W} {a w : W} {p n : Row}
    (ok : uniqueDiff ws a p n = true) (mem : w ∈ ws)
    (hp : obs w p = true) (hn : obs w n = false) : w = a := by
  simp only [uniqueDiff, Bool.and_eq_true] at ok
  have eq := List.all_eq_true.mp ok.2 w mem
  simpa [hp, hn] using eq

lemma forced_pos {f : Form} {p n : Row} {ws : List W} {a : W}
    (leaves : f.leaves.Perm (ws.map obs)) (hp : f.eval p = true) (hn : f.eval n = false)
    (single : uniqueDiff ws a p n = true) : obs a ∈ f.posCert p := by
  obtain ⟨w, cert, wp, wn⟩ := pos_separator hp hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (leaves.mem_iff.mp (posCert_leaves cert))
  rw [uniqueDiff_eq single hv wp wn] at cert
  exact cert

lemma forced_neg {f : Form} {p n : Row} {ws : List W} {a : W}
    (leaves : f.leaves.Perm (ws.map obs)) (hp : f.eval p = true) (hn : f.eval n = false)
    (single : uniqueDiff ws a p n = true) : obs a ∈ f.negCert n := by
  obtain ⟨w, cert, wp, wn⟩ := neg_separator hp hn
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (leaves.mem_iff.mp (negCert_leaves cert))
  rw [uniqueDiff_eq single hv wp wn] at cert
  exact cert

def gurvichRoles (T : W) (h : Hint) : Bool :=
  (obs T h.p && obs T h.pi && obs T h.pj) &&
    (!obs T h.n && !obs T h.ni && !obs T h.nj)

def gurvichTest (T : W) (ws : List W) (h : Hint) : Bool :=
  match ws[h.i]?, ws[h.j]? with
  | some a, some b =>
      (a != b && gurvichRoles T h) &&
        (uniqueDiff ws a h.p h.ni && uniqueDiff ws b h.p h.nj) &&
        (uniqueDiff ws a h.pi h.n && uniqueDiff ws b h.pj h.n)
  | _, _ => false

theorem gurvich_dead {T : W} {raw ws : List W} {cap : Nat} {h : Hint}
    (nd : ws.Nodup) (tightSpace : cap+1 ≤ ws.length)
    (ok : gurvichTest T ws h = true) : Dead T raw cap ws := by
  intro t fits live
  have run := live_to_run live nd
  have width := run_width run
  have tight : t+1 = (ws.map obs).length := by simp at width ⊢; omega
  obtain ⟨f, he, perm⟩ := tight_form run tight
  have leafNodup : f.leaves.Nodup := perm.nodup_iff.mpr (nd.map (fun _ _ eq => obs_inj eq))
  cases hA : ws[h.i]? with
  | none => simp [gurvichTest, hA] at ok
  | some a =>
    cases hB : ws[h.j]? with
    | none => simp [gurvichTest, hA, hB] at ok
    | some b =>
      simp only [gurvichTest, hA, hB, Bool.and_eq_true, bne_iff_ne] at ok
      obtain ⟨⟨⟨ne, roles⟩, d1, d2⟩, d3, d4⟩ := ok
      simp only [gurvichRoles, Bool.and_eq_true, Bool.not_eq_true'] at roles
      obtain ⟨⟨⟨hp, hpi⟩, hpj⟩, ⟨hn, hni⟩, hnj⟩ := roles
      have ap := forced_pos perm (by simpa [he] using hp) (by simpa [he] using hni) d1
      have bp := forced_pos perm (by simpa [he] using hp) (by simpa [he] using hnj) d2
      have an := forced_neg perm (by simpa [he] using hpi) (by simpa [he] using hn) d3
      have bn := forced_neg perm (by simpa [he] using hpj) (by simpa [he] using hn) d4
      exact ne (obs_inj (certificates_intersect_once leafNodup ap an bp bn))

end MonoGurvich64141

namespace MonoFront64141
open MonoAuto64141 MonoGurvich64141
def unpackGHint (v : Nat) : Hint :=
  let slot :=  fun i => (v >>> (5*i)) % 32
  let row := fun i => (⟨slot i % 25,Nat.mod_lt _ (by decide)⟩ : Row)
  ⟨slot 0,slot 1,row 2,row 3,row 4,row 5,row 6,row 7⟩
def hybridNode {T raw} (acts : List (Action T raw)) (prev : MapTree PlanNode) (db : MapTree Annotated)
    (k : Nat) (node : PlanNode) :=
  match node.pools with
  | [hint] => decide node.ws.Nodup && decide (k+2≤node.ws.length) && gurvichTest T node.ws (unpackGHint hint)
  | e :: b :: h :: reasons => fastRoutedTest acts prev db k {node with pools:=reasons} e b h
  | _ => false
theorem hybridNodeDead {T raw k} {acts : List (Action T raw)} {prev db node}
    (ct : Consistent T raw k prev) (pd : poolDBValid T db)
    (ok : hybridNode acts prev db k node=true) : Dead T raw (k+1) node.ws := by
  unfold hybridNode at ok
  split at ok
  next hint h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact gurvich_dead ok.1.1 ok.1.2 ok.2
  next e b h rs he => exact fastRoutedDead (node:={node with pools:=rs}) ct pd ok
  next => contradiction
theorem hybridLevel {T raw k} {acts : List (Action T raw)} {prev db tab}
    (ct : Consistent T raw k prev) (pd : poolDBValid T db)
    (ok : tab.all (hybridNode acts prev db k)=true) : Consistent T raw (k+1) tab :=
  MapTree.map_valid (l:=tab) (p:=hybridNode acts prev db k) (q:=fun n => Dead T raw (k+1) n.ws)
    ok (fun _ h => hybridNodeDead ct pd h)
theorem hybridBranchOk {T : W} {raw : List W} {k : Nat} {acts : List (Action T raw)}
    {prev : MapTree PlanNode} {db : MapTree Annotated} {v : PlanNode} {l r : MapTree PlanNode}
    (ct : Consistent T raw k prev) (pd : poolDBValid T db)
    (check : hybridNode acts prev db k v = true)
    (lo : Consistent T raw (k+1) l) (hi : Consistent T raw (k+1) r) :
    Consistent T raw (k+1) (planBranch v l r) :=
  ⟨hybridNodeDead ct pd check,lo,hi⟩
def structPlanRead (words : Array W) (pairs : PairDecoder) (wb pb ib v : Nat) : PlanNode :=
  let nw := packTake 4 v
  let v := packDrop 4 v
  let ws := (codes wb nw v).map fun i => words[i]?.getD 0
  let v := packDrop (wb*nw) v
  let terminal := v%2
  let v := v/2
  if terminal=1 then ⟨ws,[],[packTake 40 v]⟩ else
  let hits := pairs (packTake pb v)
  let v := packDrop pb v
  let hasEx := v%2
  let v := v/2
  let ex := if hasEx=1 then packTake 64 v else 0
  let v := if hasEx=1 then packDrop 64 v else v
  let width := packTake 4 v
  let v := packDrop 4 v
  let n := packTake 10 v
  let v := packDrop 10 v
  let digits := packTake n v
  let v := packDrop n v
  let nr := packTake 5 v
  ⟨ws,hits,ex :: 2^width :: digits :: codes ib nr (packDrop 5 v)⟩
def structPlanChunk (words : Array W) (pairs : PairDecoder) (wb pb ib ow offsets n v : Nat) :
    MapTree PlanNode :=
  indexedBalanced (fun _ x => stateHash x.ws)
    (fun i => structPlanRead words pairs wb pb ib (packDrop (packTake ow (packDrop (ow*i) offsets)) v)) n 0 n
end MonoFront64141

namespace t3_3_85
open MonoFront64141 MonoSlice64141
def raw : List W := [33553927, 56, 448, 33553993, 146, 292]
def target : W := 33554005
def probes : List (Row × Row) := [(0, 1), (0, 3), (0, 5), (0, 7), (0, 8), (2, 1), (2, 3), (2, 5), (2, 7), (2, 8), (4, 1), (4, 3), (4, 5), (4, 7), (4, 8), (6, 1), (6, 3), (6, 5), (6, 7), (6, 8)]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 6 :=
  root_lower (L:=5) (test:=brute target raw probes 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (brute_valid _ _ _ _)
end t3_3_85

namespace t3_3_94
open MonoFront64141 MonoSlice64141
def raw : List W := [33553927, 56, 448, 33553993, 146, 292]
def target : W := 94
def probes : List (Row × Row) := [(1, 0), (1, 5), (1, 7), (1, 8), (2, 0), (2, 5), (2, 7), (2, 8), (3, 0), (3, 5), (3, 7), (3, 8), (4, 0), (4, 5), (4, 7), (4, 8), (6, 0), (6, 5), (6, 7), (6, 8)]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 7 :=
  root_lower (L:=6) (test:=brute target raw probes 6) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (brute_valid _ _ _ _)
end t3_3_94

namespace t3_4_858
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33550351,240,3840,33550609,546,1092,2184]
def target : W := 858
def a0 : Anchor := ⟨[5,4,6,9,8,10,1,0,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],33552247,t3_3_94.target,t3_3_94.raw,[112,1792,33550343,546,33550609,1092],7,t3_3_94.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : anchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(1,0),(1,5),(3,0),(4,0),(4,5),(6,5),(8,0)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 7 1
def ne := planRead words ps 1 7 1
def j1 := (baseOK target)
theorem chk1 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 0 j1)=true) : Consistent target raw 1 tab := level_sound (T:=target) (raw:=raw) (k:=0) (db:=db0) (tab:=tab) (next:=j1) (fun _ _ h => base_dead h) db0Ok h
theorem br1 {v l r} (h : stepTest db0 target raw 0 j1 v=true) (hl : Consistent target raw 1 l) (hr : Consistent target raw 1 r) : Consistent target raw 1 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=0) (db:=db0) (next:=j1) (fun _ _ h => base_dead h) db0Ok h hl hr
def v1 : MapTree PlanNode := .nil
theorem v1Ok : Consistent target raw 1 v1 := trivial
def j2 := (symJudge acts v1)
theorem chk2 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 1 j2)=true) : Consistent target raw 2 tab := level_sound (T:=target) (raw:=raw) (k:=1) (db:=db0) (tab:=tab) (next:=j2) (symValid (acts:=acts) v1Ok) db0Ok h
theorem br2 {v l r} (h : stepTest db0 target raw 1 j2 v=true) (hl : Consistent target raw 2 l) (hr : Consistent target raw 2 r) : Consistent target raw 2 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=1) (db:=db0) (next:=j2) (symValid (acts:=acts) v1Ok) db0Ok h hl hr
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def j3 := (symJudge acts v2)
theorem chk3 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 2 j3)=true) : Consistent target raw 3 tab := level_sound (T:=target) (raw:=raw) (k:=2) (db:=db0) (tab:=tab) (next:=j3) (symValid (acts:=acts) v2Ok) db0Ok h
theorem br3 {v l r} (h : stepTest db0 target raw 2 j3 v=true) (hl : Consistent target raw 3 l) (hr : Consistent target raw 3 r) : Consistent target raw 3 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=2) (db:=db0) (next:=j3) (symValid (acts:=acts) v2Ok) db0Ok h hl hr
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def j4 := (symJudge acts v3)
theorem chk4 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 3 j4)=true) : Consistent target raw 4 tab := level_sound (T:=target) (raw:=raw) (k:=3) (db:=db0) (tab:=tab) (next:=j4) (symValid (acts:=acts) v3Ok) db0Ok h
theorem br4 {v l r} (h : stepTest db0 target raw 3 j4 v=true) (hl : Consistent target raw 4 l) (hr : Consistent target raw 4 r) : Consistent target raw 4 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=3) (db:=db0) (next:=j4) (symValid (acts:=acts) v3Ok) db0Ok h hl hr
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def j5 := (symJudge acts v4)
theorem chk5 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 4 j5)=true) : Consistent target raw 5 tab := level_sound (T:=target) (raw:=raw) (k:=4) (db:=db0) (tab:=tab) (next:=j5) (symValid (acts:=acts) v4Ok) db0Ok h
theorem br5 {v l r} (h : stepTest db0 target raw 4 j5 v=true) (hl : Consistent target raw 5 l) (hr : Consistent target raw 5 r) : Consistent target raw 5 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=4) (db:=db0) (next:=j5) (symValid (acts:=acts) v4Ok) db0Ok h hl hr
def v5 : MapTree PlanNode := .nil
theorem v5Ok : Consistent target raw 5 v5 := trivial
def j6 := (symJudge acts v5)
theorem chk6 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 5 j6)=true) : Consistent target raw 6 tab := level_sound (T:=target) (raw:=raw) (k:=5) (db:=db0) (tab:=tab) (next:=j6) (symValid (acts:=acts) v5Ok) db0Ok h
theorem br6 {v l r} (h : stepTest db0 target raw 5 j6 v=true) (hl : Consistent target raw 6 l) (hr : Consistent target raw 6 r) : Consistent target raw 6 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=5) (db:=db0) (next:=j6) (symValid (acts:=acts) v5Ok) db0Ok h hl hr
def v6 : MapTree PlanNode := .nil
theorem v6Ok : Consistent target raw 6 v6 := trivial
def j7 := (symJudge acts v6)
theorem chk7 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 6 j7)=true) : Consistent target raw 7 tab := level_sound (T:=target) (raw:=raw) (k:=6) (db:=db0) (tab:=tab) (next:=j7) (symValid (acts:=acts) v6Ok) db0Ok h
theorem br7 {v l r} (h : stepTest db0 target raw 6 j7 v=true) (hl : Consistent target raw 7 l) (hr : Consistent target raw 7 r) : Consistent target raw 7 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=6) (db:=db0) (next:=j7) (symValid (acts:=acts) v6Ok) db0Ok h hl hr
def v7 : MapTree PlanNode := .nil
theorem v7Ok : Consistent target raw 7 v7 := trivial
def rootNode : PlanNode := ⟨[],ps 0x7f,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 8 := root_plan (T:=target) (raw:=raw) (k:=7) (db:=db0) (tab:=v7) (acts:=acts) v7Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t3_4_858

namespace t4_4_13740
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33488911,240,3840,61440,33493265,8738,17476,34952]
def target : W := 13740
def a0 : Anchor := ⟨[0,2,1,3,12,14,13,15,8,10,9,11,0,0,0,0,0,0,0,0,0,0,0,0,0],33554191,t3_4_858.target,t3_4_858.raw,[33488911,61440,3840,33493249,17412,8706,34824],8,t3_4_858.lower⟩
def a1 : Anchor := ⟨[4,5,7,12,13,15,8,9,11,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],48048,t3_3_94.target,t3_3_94.raw,[176,45056,2816,4368,8736,34944],7,t3_3_94.lower⟩
def a2 : Anchor := ⟨[4,5,6,7,8,9,10,11,12,13,14,15,4,4,4,4,4,4,4,4,4,4,4,4,4],65520,t3_4_858.target,t3_4_858.raw,[240,3840,61440,4368,8736,17472,34944],8,t3_4_858.lower⟩
def a3 : Anchor := ⟨[6,7,4,5,10,11,8,9,2,3,0,1,6,6,6,6,6,6,6,6,6,6,6,6,6],33492991,t3_4_858.target,t3_4_858.raw,[240,3840,33488911,1092,2184,33489169,546],8,t3_4_858.lower⟩
def a4 : Anchor := ⟨[1,3,0,2,13,15,12,14,5,7,4,6,1,1,1,1,1,1,1,1,1,1,1,1,1],33550591,t3_4_858.target,t3_4_858.raw,[33488911,61440,240,8226,32904,33493009,16452],8,t3_4_858.lower⟩
def a5 : Anchor := ⟨[0,2,3,8,10,11,12,14,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33545485,t3_3_94.target,t3_3_94.raw,[33488909,3328,53248,33493249,17412,34824],7,t3_3_94.lower⟩
def a6 : Anchor := ⟨[14,12,13,10,8,9,2,0,1,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14],33519367,t3_3_94.target,t3_3_94.raw,[28672,1792,33488903,17412,33493249,8706],7,t3_3_94.lower⟩
def a7 : Anchor := ⟨[9,13,1,5,10,14,2,6,8,12,0,4,9,9,9,9,9,9,9,9,9,9,9,9,9],33519479,t3_4_858.target,t3_4_858.raw,[8738,17476,33493265,1792,28672,33488903,112],8,t3_4_858.lower⟩
def a8 : Anchor := ⟨[8,11,10,4,7,6,12,15,14,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8],56784,t3_3_85.target,t3_3_85.raw,[3328,208,53248,4368,34944,17472],6,t3_3_85.lower⟩
def a9 : Anchor := ⟨[0,8,4,12,3,11,7,15,2,10,6,14,0,0,0,0,0,0,0,0,0,0,0,0,0],33545693,t3_4_858.target,t3_4_858.raw,[33493265,34952,17476,33488909,3328,208,53248],8,t3_4_858.lower⟩
def a10 : Anchor := ⟨[4,12,0,8,7,15,3,11,5,13,1,9,4,4,4,4,4,4,4,4,4,4,4,4,4],33536955,t3_4_858.target,t3_4_858.raw,[33493265,34952,8738,176,45056,33488907,2816],8,t3_4_858.lower⟩
def a11 : Anchor := ⟨[11,10,8,3,2,0,7,6,4,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11],33492445,t3_3_94.target,t3_3_94.raw,[3328,33488909,208,2184,1092,33489169],7,t3_3_94.lower⟩
def a12 : Anchor := ⟨[1,3,2,5,7,6,13,15,14,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],57582,t3_3_94.target,t3_3_94.raw,[14,224,57344,8226,32904,16452],7,t3_3_94.lower⟩
def a13 : Anchor := ⟨[1,5,9,13,2,6,10,14,3,7,11,15,1,1,1,1,1,1,1,1,1,1,1,1,1],61166,t3_4_858.target,t3_4_858.raw,[8738,17476,34952,14,224,3584,57344],8,t3_4_858.lower⟩
def a14 : Anchor := ⟨[2,1,3,14,13,15,10,9,11,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],60942,t3_3_85.target,t3_3_85.raw,[14,57344,3584,17412,8706,34824],6,t3_3_85.lower⟩
def a15 : Anchor := ⟨[12,15,13,0,3,1,8,11,9,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12],33536779,t3_3_85.target,t3_3_85.raw,[45056,33488907,2816,33493249,34824,8706],6,t3_3_85.lower⟩
def a16 : Anchor := ⟨[6,7,5,2,3,1,10,11,9,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6],3822,t3_3_94.target,t3_3_94.raw,[224,14,3584,1092,2184,546],7,t3_3_94.lower⟩
def a17 : Anchor := ⟨[3,0,2,15,12,14,7,4,6,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],33542365,t3_3_85.target,t3_3_85.raw,[33488909,53248,208,32904,33493009,16452],6,t3_3_85.lower⟩
def a18 : Anchor := ⟨[9,8,10,13,12,14,5,4,6,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9],30576,t3_3_94.target,t3_3_94.raw,[1792,28672,112,8736,4368,17472],7,t3_3_94.lower⟩
def a19 : Anchor := ⟨[15,13,12,7,5,4,3,1,0,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15],33534139,t3_3_94.target,t3_3_94.raw,[45056,176,33488907,32904,8226,33493009],7,t3_3_94.lower⟩
def a20 : Anchor := ⟨[5,6,7,9,10,11,13,14,15,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],61152,t3_3_85.target,t3_3_85.raw,[224,3584,57344,8736,17472,34944],6,t3_3_85.lower⟩
def a21 : Anchor := ⟨[13,14,12,1,2,0,5,6,4,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13],33517687,t3_3_85.target,t3_3_85.raw,[28672,33488903,112,8226,16452,33493009],6,t3_3_85.lower⟩
def a22 : Anchor := ⟨[7,4,5,11,8,9,3,0,1,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],33491899,t3_3_85.target,t3_3_85.raw,[176,2816,33488907,2184,33489169,546],6,t3_3_85.lower⟩
def a23 : Anchor := ⟨[10,9,8,6,5,4,2,1,0,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],33490807,t3_3_85.target,t3_3_85.raw,[1792,112,33488903,1092,546,33489169],6,t3_3_85.lower⟩
def anchors : Array Anchor := #[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a0,a0,a0,a0,a0,a0,a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : anchorsPass target anchors 5=true := by decide +kernel
def pd := poolChunk target anchors 5
def pe := poolRead target anchors 5
def db0 := pd 0 30 28 0x30488000c12130e41518c18c140000504a4c38c14528a50510001052800050c84e28c14020641518a29454728e30514e29414400051488a28c14028a5150cc28c14500051484e38c1400005149c00105260003049400141240005148c000000200000004000c120
theorem db0Ok : poolDBValid target db0 := packed_db_ok rootsOk 0 30 28 _
def db1 := pd 29 41 28 0xa29600038e505240000018254000000000d000000a091800000000000000028e40000819454b00071460a50000006149c0000028a5a000a294143000000c29000038e51d000000000018000a294544000514a2a0000000514ac001c718294000819854700060cc1a180000051490001c528286000001452000051c61a400030a3050503983182c0000c38c141
theorem db1Ok : poolDBValid target db1 := packed_db_ok rootsOk 29 41 28 _
def db2 := MapTree.node 28 (pe 0x824c18c160).1 db0 db1
theorem db2Ok : poolDBValid target db2 := ⟨readPass rootsOk 0x824c18c160,db0Ok,db1Ok⟩
def db3 := pd 58 41 28 0xa39200038a3051c0014528284000e28c14300040cc1a1800000614900018320684000001453041260c60b100028e30d3d03983182c4000c18c142000000a09680038e305080000028a4a000001052f00071460a100000050c94000002864c000a28c142000000000300000000014000002865c0000018320000714a3a0000000414b0001c5282920000010320
theorem db3Ok : poolDBValid target db3 := packed_db_ok rootsOk 58 41 28 _
def db4 := pd 87 41 27 0x20920650590001c7282940000018522000000609300000040c9c0000020646000001832200040ca1a300028a3051c0018720684000001052100000081910000000001c00000000060000010324000514a3a200038e5053400000306480000014331000714a3a200000041494001c52829a000000000b000000c2950000003049c00000306460000000004
theorem db4Ok : poolDBValid target db4 := packed_db_ok rootsOk 87 41 27 _
def db5 := MapTree.node 86 (pe 0x9).1 db3 db4
theorem db5Ok : poolDBValid target db5 := ⟨readPass rootsOk 0x9,db3Ok,db4Ok⟩
def db6 := MapTree.node 57 (pe 0xa294740).1 db2 db5
theorem db6Ok : poolDBValid target db6 := ⟨readPass rootsOk 0xa294740,db2Ok,db5Ok⟩
def db7 := pd 115 41 28 0xc296a093123058800000000200000010530000000a19a20731230588000002866672ca28c16200062460a10002065154c00145282940000010534000000a199000000504a800147186a8000c28c15240e40ca0b2000000304c800103282880000000012000714a0a500030e40d0c0014728aa60000014533000000609480030660d10001c718292000c490342
theorem db7Ok : poolDBValid target db7 := packed_db_ok rootsOk 115 41 28 _
def db8 := pd 144 41 28 0x61cc1a1000000000280018718298724e2903620000008299800000304900000018258000e290342000000c196800000614a40018930686000001433628260cc1b180028e3050400143286ac81ca29416d00040c82a080038e3051000147186aa000c28c14c0000000009800000414d40000028658000001053200040cc1a100030640d0c0010320684000a28c14a
theorem db8Ok : poolDBValid target db8 := packed_db_ok rootsOk 144 41 28 _
def db9 := MapTree.node 143 (pe 0x8194353).1 db7 db8
theorem db9Ok : poolDBValid target db9 := ⟨readPass rootsOk 0x8194353,db7Ok,db8Ok⟩
def db10 := pd 173 52 28 0xa194355392824c38c18000061ce29456300081ce39416a000000c390541000000a394550000824c38c16000000000145370005144094573000804a294563000000c38c147000824c08c16000000000143350000004094553000000a094553000000001053600081c809416400061cc08c1600000008190340000000a38c146000514c29056600061cc38c160000000c290546000000c38c140000000000c133000000001032a000000e28c1440000000014723
theorem db10Ok : poolDBValid target db10 := packed_db_ok rootsOk 173 52 28 _
def db11 := pd 202 41 27 0x18739650590001cb28288000e58c14000071ca2a120728a30580001872068e61ce58c16000040ca1a580028251530c09c5282c8804a28c16000061c60a998738e3058000185202aa000819834000061cc4a10003965150c0000031244000001432b00041482ab18930a30594001832068881cc19036430e714a0b200038a5150d03987206c681cc39416d
theorem db11Ok : poolDBValid target db11 := packed_db_ok rootsOk 202 41 27 _
def db12 := MapTree.node 201 (pe 0xc290151).1 db10 db11
theorem db12Ok : poolDBValid target db12 := ⟨readPass rootsOk 0xc290151,db10Ok,db11Ok⟩
def db13 := MapTree.node 172 (pe 0x1832a).1 db9 db12
theorem db13Ok : poolDBValid target db13 := ⟨readPass rootsOk 0x1832a,db9Ok,db12Ok⟩
def db14 := MapTree.node 114 (pe 0xc38c152).1 db6 db13
theorem db14Ok : poolDBValid target db14 := ⟨readPass rootsOk 0xc38c152,db6Ok,db13Ok⟩
def db15 := pd 230 41 28 0x40e60c81b100038e505100000020262514a39457330e40ca0b214530e415980000028a5061cc18c16000071ca2a1a0730630590001831828861ce39456340e61ca0b52073065159c0000028650514e394563000000a09120930630590001872869681cc19456300041482a700030a5154ce4945182c481cc394164000000a299000000514d100945282c8000e28c149
theorem db15Ok : poolDBValid target db15 := packed_db_ok rootsOk 230 41 28 _
def db16 := pd 259 41 28 0x40ca2a20000005149903981182d2514609436b38240cc2b180030e3052904981182c8000609434b000000000b800000000580010328aa00000014337000000809b00030a415480018718284000001453538e40c82b900030a405580010320aa4724a38c16500051ca2a600038e505080014728696000819454328a51ca1b59872065158c00185202a8000c198342
theorem db16Ok : poolDBValid target db16 := packed_db_ok rootsOk 259 41 28 _
def db17 := MapTree.node 258 (pe 0xe294142).1 db15 db16
theorem db17Ok : poolDBValid target db17 := ⟨readPass rootsOk 0xe294142,db15Ok,db16Ok⟩
def db18 := pd 288 52 28 0x81ca294160000000c190340000000a294140000000e394143000000c198340000000e38c14d000000000c12d000000e58c142000000c198547000000829055100000000143300000000010531000824c18c163000000a19434f00081cc394169000000c29014e3928248194584000000819454600081cc198567000000001432f000514e394163000000c390552000000a39454b0008248194564000514a394373000000e29414000061c8194564000000a394353
theorem db18Ok : poolDBValid target db18 := packed_db_ok rootsOk 288 52 28 _
def db19 := pd 317 52 27 0x61ce29456400081ca294560000824e29416d00081ce394169000000c390545496724a28c182000000e594544000000e594540000000e294544000000c090550000000001052e000804a294163000804a28c162000000c290157000000a09454b00070ca28c162000000c38c14b000000c38c1500000008198542000000c28c153000000c390344000000c390340000000e39414000071ca38c161000824a28c162000000a38c152000000a194357
theorem db19Ok : poolDBValid target db19 := packed_db_ok rootsOk 317 52 27 _
def db20 := MapTree.node 316 (pe 0x81cc190360).1 db18 db19
theorem db20Ok : poolDBValid target db20 := ⟨readPass rootsOk 0x81cc190360,db18Ok,db19Ok⟩
def db21 := MapTree.node 287 (pe 0x14120).1 db17 db20
theorem db21Ok : poolDBValid target db21 := ⟨readPass rootsOk 0x14120,db17Ok,db20Ok⟩
def db22 := pd 345 41 28 0xc4900003965050c00147186a2000e390347402514a2b2209302305880010128286000c08c142000714c2a000030e50d15049c5182c4834a294163000000a2971872025058ca294128ad681cc08c16200060c81a480030660d2503945282d2604e28c162000514a0a4a0d28a3058903987206c8000e38c14700071ca2a020730640d8cc39c5282c681ca28c162
theorem db22Ok : poolDBValid target db22 := packed_db_ok rootsOk 345 41 28 _
def db23 := pd 374 41 27 0x1c928e3058503987206c0000c18c14330e71ca2b20002065050cc3903282c6514a39456b39240c82b92073063058c0000028a5e514e29416338a51460b100038e515100014718298000a28c14431261c60b60000006148c00147286a0000a298543000714a0a380020650d400010330a86000c19834d402514a0b480038a40d0104987182c4000819034a
theorem db23Ok : poolDBValid target db23 := packed_db_ok rootsOk 374 41 27 _
def db24 := MapTree.node 373 (pe 0x61ce594564).1 db22 db23
theorem db24Ok : poolDBValid target db24 := ⟨readPass rootsOk 0x61ce594564,db22Ok,db23Ok⟩
def db25 := pd 402 41 28 0x71c81a520128a51580e49c1206c4000e09034300070481a100028a50534001c530a88000c39434c39260c81b120d30640d8900945182c6704a38c17040660c81b100038e51d1103981182da5146094370000304a1a8000000304ac0014528a84000c28c146000000a29480000060ca40000000022000001013700061482a080038e40d080000020a56000c19034d
theorem db25Ok : poolDBValid target db25 := packed_db_ok rootsOk 402 41 28 _
def db26 := pd 431 41 27 0x38240d100014531288000a298940000504c1a200038240d000014530a800000018923000000619b00028e50d14001c520688000e29034330e71ca2b000028a60d0c0014728698000a29854400000060980000003048cc490328ae0724e59036200072c81a100028a60d1104987206c4604e29416d000204a2a600020640d1cc39cb28ac00000018924
theorem db26Ok : poolDBValid target db26 := packed_db_ok rootsOk 431 41 27 _
def db27 := MapTree.node 430 (pe 0xa38c34e).1 db25 db26
theorem db27Ok : poolDBValid target db27 := ⟨readPass rootsOk 0xa38c34e,db25Ok,db26Ok⟩
def db28 := MapTree.node 401 (pe 0x14531).1 db24 db27
theorem db28Ok : poolDBValid target db28 := ⟨readPass rootsOk 0x14531,db24Ok,db27Ok⟩
def db29 := MapTree.node 344 (pe 0xe294540).1 db21 db28
theorem db29Ok : poolDBValid target db29 := ⟨readPass rootsOk 0xe294540,db21Ok,db28Ok⟩
def db30 := MapTree.node 229 (pe 0xc19034a).1 db14 db29
theorem db30Ok : poolDBValid target db30 := ⟨readPass rootsOk 0xc19034a,db14Ok,db29Ok⟩
def pairsData : List (Row × Row) := [(2,0),(2,1),(2,4),(2,6),(2,14),(3,0),(3,1),(3,9),(3,11),(3,15),(5,0),(5,1),(5,4),(5,6),(5,9),(7,4),(7,6),(7,11),(7,14),(7,15),(8,0),(8,1),(8,4),(8,9),(8,11),(10,6),(10,9),(10,11),(10,14),(10,15),(12,0),(12,4),(12,6),(12,14),(12,15),(13,1),(13,9),(13,11),(13,14),(13,15)]
def ps := decodePairs pairsData
def action0 : Action target raw := ⟨[0,4,8,12,1,5,9,13,2,6,10,14,3,7,11,15,16,17,18,19,20,21,22,23,24],[⟨8,false,9⟩,⟨132,false,6⟩,⟨2114,false,3⟩,⟨33522721,true,0⟩,⟨16912,true,3⟩,⟨8448,true,6⟩,⟨4096,true,9⟩],by decide +kernel,by decide +kernel⟩
def acts : List (Action target raw) := [action0]
def words : Array W := #[36,240,264,288,384,504,1056,1152,3840,4080,4100,4104,4224,4340,4344,7940,7944,8064,8200,8738,9002,9122,9216,9456,12040,12066,12838,12842,12962,16166,16290,17476,17652,17764,17860,21580,21700,26214,34952,35240,36008,36744,39052,40844,43690,44168,44970,52428,52476,53196,61440,61680,61728,61824,62496,62532,62592,62708,62820,63624,63736,63912,64170,64716,64764,65280,65314,65348,65416,65450,65484,33488911,33489151,33489199,33489295,33489967,33492751,33493135,33493265,33493279,33493489,33493503,33494321,33494417,33496863,33497647,33498127,33500975,33501461,33501465,33501871,33502003,33502015,33502195,33502207,33502481,33502495,33502705,33505075,33505087,33506559,33510741,33510751,33510901,33510911,33525647,33528217,33533871,33550351,33550833,33551701,33551861]
def nd := structPlanChunk words ps 7 40 11
def ne := structPlanRead words ps 7 40 11
theorem prev0Ok : Consistent target raw 0 .nil := trivial
def v1 : MapTree PlanNode := .nil
theorem v1Ok : Consistent target raw 1 v1 := trivial
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def j5 := hybridNode acts v4 db30 4
theorem chk5 {tab : MapTree PlanNode} (h : tab.all j5=true) : Consistent target raw 5 tab := hybridLevel (T:=target) (raw:=raw) (k:=4) (db:=db30) (acts:=acts) (prev:=v4) (tab:=tab) v4Ok db30Ok h
theorem br5 {v l r} (h : j5 v=true) (hl : Consistent target raw 5 l) (hr : Consistent target raw 5 r) : Consistent target raw 5 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=4) (db:=db30) (acts:=acts) (prev:=v4) v4Ok db30Ok h hl hr
def v5b0 := nd 10 0xef766c3eb89860a6cd5c414ae15c00 12 0x2394848861c4667cccf02c47a909110576dcccf120582e6a122286dd7294b3c0b11ed424450dbae52667816325a779460b7564c7cf02cb2314f408372a89cf1005829530c3206dd49f293c0b196d3bca305ba9333c501632da779460b74c747cf02cb20d4f40837298d4f100588b50de8106e53131f3c0b10cd4244515ba6333c6886
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b0Ok : Consistent target raw 5 v5b0 := chk5 (tab:=v5b0) (by decide +kernel)
def v5b1 := nd 10 0x373c72c59ba1770169448bb19000 11 0x8f6a122187120b7333c0b11ea424430e23b6e66781632da779440c66ea4ccf02c47b509110388dd4999e0588f3b0c31870dca6333c0b11ed424440e2374c66781632da779440bf6ea4ccf02c479d8618c372dd4999e0588f3b0c3186e5ba6333c4b11ea424450dbb3526678160000000140bf97f446e667815
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b1Ok : Consistent target raw 5 v5b1 := chk5 (tab:=v5b1) (by decide +kernel)
def v5b2d := ne 0x11ed4244416237273c4816
def v5b2 := planBranch v5b2d v5b0 v5b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b2Ok : Consistent target raw 5 v5b2 := br5 (v:=v5b2d) (by decide +kernel) v5b0Ok v5b1Ok
def v5b3 := nd 10 0x366c3eb89860a6cd5c414ae15c00 11 0x17286b11017690c93a11d82e50d62202ecf9e39423b196d3b8a30e237333c0c764b94d79462b852809cf8ec17b469110188e4cce031d88f6b0c8206dd7262f3a3b11e76190415fae2d380c7622dac32061bf4c64bce8ec9729af10c564b8fdc0405966629e8106dd513a2200b2cc353d020dba635444016
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b3Ok : Consistent target raw 5 v5b3 := chk5 (tab:=v5b3) (by decide +kernel)
def v5b4 := nd 10 0x380ca6c59ba1770169414ae15c00 11 0x5ed1a44406239274044760bda348880c46e668018ec00000002817faf688dccd08ea17286910c188c9019a11d82f60883282edca033423b05ec1186505db93e6684760bda358880bb72668088ec00000003d7122f676e4cd08ea17b46b110176dccd0071d82e50d62182f5a1f33423b192d42ca315f9f39404476
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b4Ok : Consistent target raw 5 v5b4 := chk5 (tab:=v5b4) (by decide +kernel)
def v5b5d := ne 0x192d62ca30df9f26468476
def v5b5 := planBranch v5b5d v5b3 v5b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b5Ok : Consistent target raw 5 v5b5 := br5 (v:=v5b5d) (by decide +kernel) v5b3Ok v5b4Ok
def v5b6d := ne 0x196a1bd020dba6263e8816
def v5b6 := planBranch v5b6d v5b2 v5b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b6Ok : Consistent target raw 5 v5b6 := br5 (v:=v5b6d) (by decide +kernel) v5b2Ok v5b5Ok
def v5b7 := nd 10 0xef766c3eb89860a6cd5c414ae15c00 12 0x33da75b0a1b24c84cd18ec17b46910c18905b99a11d82f68d6218315db733423b05ed1ac430623b6e66847632dac71441bf76dccd08ec17b046194176e5b99a11d82f50d62202edcb333423b05ed1ac4405db75c6684760bda348880c46ea4cd08ec17b46b110188dd319a11d8c96b1c5106fdda533423b05ea1a44505cb252668476
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b7Ok : Consistent target raw 5 v5b7 := chk5 (tab:=v5b7) (by decide +kernel)
def v5b8 := nd 10 0x366c3eb89860a6cd5c414ae15c00 11 0x65b4ef28836ebd319a13d88f68d62282dd72633427b11ed1ac4505bac4c6684f60bca3488a0b964a49d38ec17146910c188c9013a71d82f50d62282dd92633424b05ca1ac4305db23e668496219a8488a2b752667c802cb3314e408376e49d1111d8cf6a12c286c94a033463b19ed3ad850da263e668c76
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b8Ok : Consistent target raw 5 v5b8 := chk5 (tab:=v5b8) (by decide +kernel)
def v5b9d := ne 0x19ed42d850d9273e668c76
def v5b9 := planBranch v5b9d v5b7 v5b8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b9Ok : Consistent target raw 5 v5b9 := br5 (v:=v5b9d) (by decide +kernel) v5b7Ok v5b8Ok
def v5b10 := nd 10 0x366c3eb89860a6cd5c414ae15c00 11 0x9729ab1105767cc55a005966629c8082ed055254043192d3b8a306237ab3c40165918a72041bb735678802c14a98619056ea6acf120588f6a12c286c94a0ab3c3b048a6ac441dda0ab3c48864bd85234a3b7524ea5102cb7b0a451476ea4cd19e059666208a28edd319a33c4b196d3bca20dfb74c6684f6
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b10Ok : Consistent target raw 5 v5b10 := chk5 (tab:=v5b10) (by decide +kernel)
def v5b11 := nd 10 0x373c72c59ba1770169448bb15c00 11 0x12f50d6220aedcb3ab404325ea1ac44160b94d5680863246c59441bf7696ad010c9729ab10c588f0fd5a02192e5356218b11da0ab404325ca6ac43160bb415680865998a72020c07682ad010c0329ab28c57eed055a02192f6148328aedca0ab404300000000f6c40dc9db9ab4042a5ea1ac441ddb7ab404886
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b11Ok : Consistent target raw 5 v5b11 := chk5 (tab:=v5b11) (by decide +kernel)
def v5b12d := ne 0x25ca6ac4315dae3f568086
def v5b12 := planBranch v5b12d v5b10 v5b11
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b12Ok : Consistent target raw 5 v5b12 := br5 (v:=v5b12d) (by decide +kernel) v5b10Ok v5b11Ok
def v5b13d := ne 0x11e76186305cb74c6684f6
def v5b13 := planBranch v5b13d v5b9 v5b12
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b13Ok : Consistent target raw 5 v5b13 := br5 (v:=v5b13d) (by decide +kernel) v5b9Ok v5b12Ok
def v5b14d := ne 0x5ea1ac4505d344c668476
def v5b14 := planBranch v5b14d v5b6 v5b13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b14Ok : Consistent target raw 5 v5b14 := br5 (v:=v5b14d) (by decide +kernel) v5b6Ok v5b13Ok
def v5b15 := nd 10 0xf2b73c72c59ba1770169448bb15c00 12 0x30f102fe484dd4d79e0542b3b1c3202c94a0ae667b05676186415ba6af3c481623da84b0a1b25282bcf02c47958641056eb935f031d964614c818afd35f32063b2ccc5390105cb24d5688865998a72041bb6f5688802cb3314e404176c9055a2218cf6a12c286c94a0ab4443000003d0fe840149da0ab444284ca6ac441dd9fab444886
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b15Ok : Consistent target raw 5 v5b15 := chk5 (tab:=v5b15) (by decide +kernel)
def v5b16 := nd 10 0x373c3eb89860a6cd5c414ae15c00 11 0x12f50d6228add626b9404300000001705ccb59ba6b86682a5ca1ac441dd9fb47280862254779460b75296e4f02c44a8ef28816ea6e199e058cf6a12c286c949faf440b19ed425850d926415e888632da779440b764a6bcf02c65b4ee288188c8fd79e058cb69dc5182edbd79e200b0567618640dba9ae667816
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b16Ok : Consistent target raw 5 v5b16 := chk5 (tab:=v5b16) (by decide +kernel)
def v5b17d := ne 0x567618640dba9ae4e7816
def v5b17 := planBranch v5b17d v5b15 v5b16
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b17Ok : Consistent target raw 5 v5b17 := br5 (v:=v5b17d) (by decide +kernel) v5b15Ok v5b16Ok
def v5b18 := nd 10 0x373c72c59ba176cd5c414ae15c00 11 0x12f3b5c320ac9367b8200325e71186515de53f70c81623ce230c83b74d82f9902cb71daf288364bd367333d88e68d62286dd367333c0b00000740005dcb49ba6ce667a99623b8a205d9fb35c40164b94d59483bfce4c6088ec9721ab2905779cf9c111d92e6356520aef39f26463b19223b8a20621fb3544016
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b18Ok : Consistent target raw 5 v5b18 := chk5 (tab:=v5b18) (by decide +kernel)
def v5b19 := nd 10 0x366c3eb89860a6cd5c414ae15c00 11 0xb3314e408376e6ad0111d96f1200a20eedb99a3423b05ed1ac4505bad33427476325ac71462c46e4e84c8ec65b58e28c576dccd0991d8c16b1c518aedb99a1223b04c2400a41ddb9333a447632da779440bfdc98ccf02c97a90b11456fa935c32058cb69de5102fdbea333c0b11ed42c450dbaed4667816
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b19Ok : Consistent target raw 5 v5b19 := chk5 (tab:=v5b19) (by decide +kernel)
def v5b20d := ne 0x11cd42c4505bea4c80ccf6
def v5b20 := planBranch v5b20d v5b18 v5b19
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b20Ok : Consistent target raw 5 v5b20 := br5 (v:=v5b20d) (by decide +kernel) v5b18Ok v5b19Ok
def v5b21d := ne 0x19e8284e405ba9c6667816
def v5b21 := planBranch v5b21d v5b17 v5b20
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b21Ok : Consistent target raw 5 v5b21 := br5 (v:=v5b21d) (by decide +kernel) v5b17Ok v5b20Ok
def v5b22 := nd 10 0x366c3eb89860a6cd5c414ae15c00 11 0x44a8ee2883767ee19a11d92b6148328eed055a1304319e3404e30e1374d5e847633c6809ca1bb6f5ccd08ec67b509614364a5057a11d8cf69d6c286d131faf423b19ed42d850d9273f5e847633da75b0a1b24c86bd08ec65b4ee28c388debce031d826535e218ac94a0ab464304ca6ac441dda0ab444486
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b22Ok : Consistent target raw 5 v5b22 := chk5 (tab:=v5b22) (by decide +kernel)
def v5b23 := nd 10 0x366c3eb89860a6cd5c414ae15c00 11 0x67350939437682bd5a0218293b0c3206dd4d7ab3c0b19e3404e40dba6c66684f62254779441b74d70cd09ec159d8619016e9ab99a13d82f68d62282dd726c5423b05676186415ba9af3e60160acec70c81b25282bcf98c1329af10c564a5055a3418265356220eed055a34043048a6ac441dda0ab467886
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b23Ok : Consistent target raw 5 v5b23 := chk5 (tab:=v5b23) (by decide +kernel)
def v5b24d := ne 0x112a3bca20dba6b8668476
def v5b24 := planBranch v5b24d v5b22 v5b23
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b24Ok : Consistent target raw 5 v5b24 := br5 (v:=v5b24d) (by decide +kernel) v5b22Ok v5b23Ok
def v5b25 := nd 10 0x366c3eb89860a6cd5c414ae15c00 11 0x65b58f28837edf519a11d82f68d62282dd76a33423b25ec2986515da5cf5680864bd8520ca2bbce82ad010c17b0461941779cfdd331d80e68d22282dd4e7b64e3b11cd1ac4505ba6ce6684f60bce230c80b74d86f998ecb7150051017682f55a02180e68d62202edbe733423b01cd1ac4405da5ce668476
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b25Ok : Consistent target raw 5 v5b25 := chk5 (tab:=v5b25) (by decide +kernel)
def v5b26 := nd 10 0x366c3eb89860a6cd5c414ae15c00 11 0xb0b0e619076fb1357334188f3b0c3183bdba633427b2dec4014515bec4c668d0603d8520ca1bbd59d05510c17b046194177bdb99a11d96e1200a18aef69f33463b196d638a20dbec5266847633c6809c61b9d898cd08ec65b58e288389b0f99a11d8ce6a027286ef62033423b11ed280e51ddea4172a886
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b26Ok : Consistent target raw 5 v5b26 := chk5 (tab:=v5b26) (by decide +kernel)
def v5b27d := ne 0x25ea1ac450dbea4c66ad06
def v5b27 := planBranch v5b27d v5b25 v5b26
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b27Ok : Consistent target raw 5 v5b27 := br5 (v:=v5b27d) (by decide +kernel) v5b25Ok v5b26Ok
def v5b28d := ne 0x19cd424e50dda0b9568086
def v5b28 := planBranch v5b28d v5b24 v5b27
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b28Ok : Consistent target raw 5 v5b28 := br5 (v:=v5b28d) (by decide +kernel) v5b24Ok v5b27Ok
def v5b29d := ne 0x2dec401451dba6334684f6
def v5b29 := planBranch v5b29d v5b21 v5b28
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b29Ok : Consistent target raw 5 v5b29 := br5 (v:=v5b29d) (by decide +kernel) v5b21Ok v5b28Ok
def v5b30d := ne 0x25e72906515db96f568086
def v5b30 := planBranch v5b30d v5b14 v5b29
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b30Ok : Consistent target raw 5 v5b30 := br5 (v:=v5b30d) (by decide +kernel) v5b14Ok v5b29Ok
def j6 := hybridNode acts v5b30 db30 5
theorem chk6 {tab : MapTree PlanNode} (h : tab.all j6=true) : Consistent target raw 6 tab := hybridLevel (T:=target) (raw:=raw) (k:=5) (db:=db30) (acts:=acts) (prev:=v5b30) (tab:=tab) v5b30Ok db30Ok h
theorem br6 {v l r} (h : j6 v=true) (hl : Consistent target raw 6 l) (hr : Consistent target raw 6 r) : Consistent target raw 6 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=5) (db:=db30) (acts:=acts) (prev:=v5b30) v5b30Ok db30Ok h hl hr
def v6b0 := nd 11 0x10f1d2b475a29ccf819224e2f02f000 11 0xcb69de5202dd3199e284017668ba1388f280164c08c63f16b374c6678902c64b4ef29016e9898f9e200ba7108000c82efbfb60374c4c7cf02c43350911876e989cf1a200ba714e4280216c7a45fc2f99293e5278162394c78882b2527c9cf0a05c00001e07bdfe07ced1939e200b00000380f7bfc2f9d9f373c401623948488a2bb3e4c84f1005c8e5212228eecf939e384017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b0Ok : Consistent target raw 6 v6b0 := chk6 (tab:=v6b0) (by decide +kernel)
def v6b1 := nd 11 0x16f6afd01946ee9ae2d74f264043800 11 0x5ed4246615fac3e4e78802e472909110576b8f939e200b992d3bca305baa4c4e78802e47b50911836ea5319273c0ba71600bdd9a12f90004880000000100000003811854f2166ea53199e0588e531e220ac971f273c101760a9c458020b20bbefed80dd5139e200b192d3bca305ba93e4e78202eae1a8a716a04b19001220000000040000000805245e4b59ba9324e7816688d21a1b494e25a2088c111a202e30000000040000000e04205fcb59ba9333c0ab0b4e42f0061605241f8b59ba9273c4816
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b1Ok : Consistent target raw 6 v6b1 := chk6 (tab:=v6b1) (by decide +kernel)
def v6b2d := ne 0xca5388b004160177dfdb11ba6353c4016
def v6b2 := planBranch v6b2d v6b0 v6b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b2Ok : Consistent target raw 6 v6b2 := br6 (v:=v6b2d) (by decide +kernel) v6b0Ok v6b1Ok
def v6b3 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0x164628c8106dd7ac273c40170b948488a2bb5e949cf1005c2e52122106c97294a7e78170b94848841b258a529f9e05c8f6a12230add729273c40170b94848841b258992a09e21c8f6a12230add726333c40172394848861b25ca4f999e05c8f6a12230add726273c401723da8488c2b758a49cf1005c8f6a12230add626333c4017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b3Ok : Consistent target raw 6 v6b3 := chk6 (tab:=v6b3) (by decide +kernel)
def v6b4 := nd 11 0x128a223a2688b99441f03242f02f000 11 0x570bdda32712436403c80000000100000003800817f2fe6ec94999e0588f5212230add929273c481769a9c5a8b5d24e402c8802917f2fe88dc9cf100588f5212230add9a6333c40172394848861b364a4f999e05c8f5212230add926333c481768cc15388e4900c2080a07fcbfa2323e66781623ce230cc2bb6e809cf1005da6ace4e238500a20000000100000000a00615fcbf9db7333c401623d48488a3bb6e4e7891005c8e5212220aed99f333c4017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b4Ok : Consistent target raw 6 v6b4 := chk6 (tab:=v6b4) (by decide +kernel)
def v6b5d := ne 0x8e5212220aed91f333c4817
def v6b5 := planBranch v6b5d v6b3 v6b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b5Ok : Consistent target raw 6 v6b5 := br6 (v:=v6b5d) (by decide +kernel) v6b3Ok v6b4Ok
def v6b6d := ne 0x2e5212218aed6253f3c4017
def v6b6 := planBranch v6b6d v6b2 v6b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b6Ok : Consistent target raw 6 v6b6 := br6 (v:=v6b6d) (by decide +kernel) v6b2Ok v6b5Ok
def v6b7 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0x8e52122187059a63e6678172394848861c46498f999e05ccb69de5182fdba6333c401723d48488a2bb6ea49cf1005c2e5212230afdda5273c401723d48488a2bb6e98ccf1005c8e52122186ed9293e6678172394848882c4787c9cf1005c8f3b0c320ae5ba9273c401723cec30c82b96e98ccf1005d64128c8106fdda0273c4017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b7Ok : Consistent target raw 6 v6b7 := chk6 (tab:=v6b7) (by decide +kernel)
def v6b8 := nd 11 0x1089e2366610aa9261ee2aa3dc2f000 11 0x5918a32041bf6eb09cf1005cc969de518319ba9273c401723da8488a2c46ea49cf1005c8f52122306dd9294c66781723cec30c82c372989cf1005c8f3b0c32070dba6324e78172394848861c464a4f999e05da4b004e23d2a01a4800e2bf968436e98ccf02c47b509114588dd3139e200ba715b8ba07a840349003857f2fe82dd3199e0588f6a12228b05ba6273c4817
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b8Ok : Consistent target raw 6 v6b8 := chk6 (tab:=v6b8) (by decide +kernel)
def v6b9d := ne 0xc969de5182fdba9273c4017
def v6b9 := planBranch v6b9d v6b7 v6b8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b9Ok : Consistent target raw 6 v6b9 := br6 (v:=v6b9d) (by decide +kernel) v6b7Ok v6b8Ok
def v6b10 := nd 10 0x3e0e0b17ae63475978468bc17800 11 0x2e50d62182c94264066747722cac32082bf4c64b4e031dc00002ab47fa05fcd9320333a3b05e71186505ba6325e7018ee9c5e30b004101e0dddcb59ba6325e74764b94c78883b2527ee130405c8f6a12220b120b7273c40172394848861c482c8f999e05c8f5212220b11db7273c40172394848861c476c8f999e05cc969dc5182fddb7273c4017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b10Ok : Consistent target raw 6 v6b10 := chk6 (tab:=v6b10) (by decide +kernel)
def v6b11 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0x3947ac9c47a400b2010edc48bf9db933380c760bda3588a0bb6e66709031dc2e50d62202ed92033384c7723da80b0c2b75eb8cce031dc2e68d22302dd7294b380c770bda3488c0b75ca4cce031dc8f6a02c306dd7264066747723cac320a2b75c98b4e031dc8b530c8106dd626406674770bda3588c0b75a98cce031dc8f6b1c828aed7253f380c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b11Ok : Consistent target raw 6 v6b11 := chk6 (tab:=v6b11) (by decide +kernel)
def v6b12d := ne 0x2714e42802141c4dddcb59bad33380c76
def v6b12 := planBranch v6b12d v6b10 v6b11
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b12Ok : Consistent target raw 6 v6b12 := br6 (v:=v6b12d) (by decide +kernel) v6b10Ok v6b11Ok
def v6b13d := ne 0x8f388c330aedcb7273c4017
def v6b13 := planBranch v6b13d v6b9 v6b12
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b13Ok : Consistent target raw 6 v6b13 := br6 (v:=v6b13d) (by decide +kernel) v6b9Ok v6b12Ok
def v6b14d := ne 0x8f5212230add9a9273c4017
def v6b14 := planBranch v6b14d v6b6 v6b13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b14Ok : Consistent target raw 6 v6b14 := br6 (v:=v6b14d) (by decide +kernel) v6b6Ok v6b13Ok
def v6b15 := nd 10 0x3d8deb1cafa3475978468bc17800 11 0x2f388c3202e5ba633384c770bd43488c0b766a4cce031dc2f50d22302e592933380c770bda3488a0c4724e708031dda1a711510091010a45fcbda23733380c760bda3488a0c46e4e709031dc2e50d222031199f33380c770b94348880c46480cce031dc2f60883302edca033380c770bce230cc0bb727ccce031dc2f388c3302edba033380c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b15Ok : Consistent target raw 6 v6b15 := chk6 (tab:=v6b15) (by decide +kernel)
def v6b16 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0x2f388c320309ba6406674770bce230c80c37298cce031dc2f68d6228305ca633380c770bda3588a0c46e98cce031dccb69de5186fdba933380c775b8ed79462bf6e990199d1dc8b6b1c8106edca6406674775b8ed79462bf64990199d1dd6e3b5e518aedba640667477325a771461bf7694cce031dc2f388c3202e5ba933380c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b16Ok : Consistent target raw 6 v6b16 := chk6 (tab:=v6b16) (by decide +kernel)
def v6b17d := ne 0x2f388c3202e5ba640667477
def v6b17 := planBranch v6b17d v6b15 v6b16
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b17Ok : Consistent target raw 6 v6b17 := br6 (v:=v6b17d) (by decide +kernel) v6b15Ok v6b16Ok
def v6b18 := nd 10 0x3f4e5b38b6a7c75978468bc17800 11 0x2f68d6220315db733380c770bda358880c476dccce031dccb69dc5186fddb733380c770bce230cc0bb72dccce031dc2f50d62282edcb333380c7785a9c61642b27201040309ab09483f6eb8cce031dc8b530c818afdbac33380c770bda3588a0bb6eb8cce031dccb69de518719ba933380c770bda3488a0c46ea4cce031dc2f3888320309ca640667477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b18Ok : Consistent target raw 6 v6b18 := chk6 (tab:=v6b18) (by decide +kernel)
def v6b19 := nd 11 0x12e1e8b7362aadd2c9782342f02f000 11 0xcf41427286dd499273c0c77570bdd9427126c8802040000000080000001c3848bf8633752667818ec45a98641476ea49cf12063bb9e3100e52592940649cf8ee45b58641076e98ccf12063b91ed425861592940667818eebdd38b814e44d900a20000000040000000ed60466c33992940667c7632c6201ca4b252809cf131dc8f6a12c30ac94a0273c3c7732c6201ca4b24c80ccf131dd2653565292ed0139e244477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b19Ok : Consistent target raw 6 v6b19 := chk6 (tab:=v6b19) (by decide +kernel)
def v6b20d := ne 0x2f68d22203120b733380c77
def v6b20 := planBranch v6b20d v6b18 v6b19
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b20Ok : Consistent target raw 6 v6b20 := br6 (v:=v6b20d) (by decide +kernel) v6b18Ok v6b19Ok
def v6b21d := ne 0x2f3888320305ca640667477
def v6b21 := planBranch v6b21d v6b17 v6b20
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b21Ok : Consistent target raw 6 v6b21 := br6 (v:=v6b21d) (by decide +kernel) v6b17Ok v6b20Ok
def v6b22 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0x12e535e518b11929404e7c7732da779461c16e98ccf031dd2e535e518b05929404e7c775b8ed79462c164990199f1dc8f531c8206e5929404e7c7732da779461b764a4ccf031dcc969dc520711b939e200c7773d0201c83b364a50139f1dccb69dc51871191f333c0c775918a72062bb724e788031dccb69dc5206edb999e200c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b22Ok : Consistent target raw 6 v6b22 := chk6 (tab:=v6b22) (by decide +kernel)
def v6b23 := nd 11 0x117ded35459e9c5099902643502f000 11 0x9c420003ad782e05ecd131f33423b2b14e22c0105d6bc1702f6649cf99a11d938ac3148051110b09d4bd1da53e6684767289c458020bad782e85ecc932133423b192d42ca41df9f27406088ee17b04619817690f93a0223ba714e428021390fc8bebd9da4274044760b943588a0bb3e709d0111dc2e50d62282ecf99274064774e210000f03f20faf6767ce50111d82e50d62282ecf9323404477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b23Ok : Consistent target raw 6 v6b23 := chk6 (tab:=v6b23) (by decide +kernel)
def v6b24d := ne 0x9c5588a80413c0f093ebd9d9f26468476
def v6b24 := planBranch v6b24d v6b22 v6b23
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b24Ok : Consistent target raw 6 v6b24 := br6 (v:=v6b24d) (by decide +kernel) v6b22Ok v6b23Ok
def v6b25 := nd 11 0x11c1e6b6f622acd2a9ea26835835800 11 0x2e50d62202ed71f2740447777af89c627224f20184835e12095b3b5c7c9d08ec64b58e288376a529f27423b85ca1ac43059274c7ccd08ee17286b110176a4f9927423b85ea1186505929447c9d08ee00001b6ec10fbf66aa4f93a11d938840000002000040000000ed624048bd9929406684760b94348880b2527ca93a11dc000036dd005f7ecc94a227423b000006dbb003efd99293e568476
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b25Ok : Consistent target raw 6 v6b25 := chk6 (tab:=v6b25) (by decide +kernel)
def v6b26 := nd 10 0xd3af0a4a3475978468bc17800 10 0x325ac71441b25ea5293a11dccf531c8206c98a9404e84770b94358860bb5cb0f93a11dcc96b1c518aed7a52740447733da809cc1bb5e7cc93a11dc2e50d62182ed7293e4e84770b94348840b25ca529fa11dc2e50d22102c96294a7e84770b94348860b25ca4f99a11dc2f608c3302ed6253f404477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b26Ok : Consistent target raw 6 v6b26 := chk6 (tab:=v6b26) (by decide +kernel)
def v6b27d := ne 0x2e50d62202ed71f324e8477
def v6b27 := planBranch v6b27d v6b25 v6b26
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b27Ok : Consistent target raw 6 v6b27 := br6 (v:=v6b27d) (by decide +kernel) v6b25Ok v6b26Ok
def v6b28d := ne 0x2f388c3282c93213e668477
def v6b28 := planBranch v6b28d v6b24 v6b27
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b28Ok : Consistent target raw 6 v6b28 := br6 (v:=v6b28d) (by decide +kernel) v6b24Ok v6b27Ok
def v6b29d := ne 0x8f6a12c306c9729404e7c77
def v6b29 := planBranch v6b29d v6b21 v6b28
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b29Ok : Consistent target raw 6 v6b29 := br6 (v:=v6b29d) (by decide +kernel) v6b21Ok v6b28Ok
def v6b30d := ne 0x2f68d62282edc999c200c77
def v6b30 := planBranch v6b30d v6b14 v6b29
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b30Ok : Consistent target raw 6 v6b30 := br6 (v:=v6b30d) (by decide +kernel) v6b14Ok v6b29Ok
def v6b31 := nd 11 0x1182013a4618ab8eb1782342f02f000 11 0x2f50d62282edb93a02444770bce230cc0bb6480f99a11dc2e50d62202ed99f334044774e2aed548ea500c2110f5cd8bd9db33e6684760b94358880bb6480cd0111de032c74e2381403080008000000000002443f6122f676c9019a11d82e50d62202ed91f33404c770b94358880bb647ccd0071dccf531c7206c98ae3e4e847733da80b0c1b25eb8f99a11dccf531c7206c97ae3e4e8477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b31Ok : Consistent target raw 6 v6b31 := chk6 (tab:=v6b31) (by decide +kernel)
def v6b32 := nd 11 0x15c689cb58aefe5cdab345272c73800 11 0x7b49c5d930f264a018412140bfd7b44647ccd08ec172869110188c9013a0223b85ca1ac4305a324c7ccd08ee17b044198176e5013a0223b85ec1186605db93e4e8088ee17b046198176dcf99a0063bace7649c5e01364800890000000080000000488486ee5e0edb9f33423b3a54e22a40122401ed891793b724e8088ec17b46b114176dccd010063bace54ef5d38926c80690000000080000000500302ff5ecedb99a0223b2a759cf59389344901020000000100000000810fd8d8bd9db733400c76
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b32Ok : Consistent target raw 6 v6b32 := chk6 (tab:=v6b32) (by decide +kernel)
def v6b33d := ne 0x1e9bbd714e3538968c60911a2005660000000200000001001e1bb97b3b6e668475
def v6b33 := planBranch v6b33d v6b31 v6b32
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b33Ok : Consistent target raw 6 v6b33 := br6 (v:=v6b33d) (by decide +kernel) v6b31Ok v6b32Ok
def v6b34 := nd 11 0x10ade6b6f5ae9e50d9bd2342f02f000 11 0x17a86911816ec9493a0263b85e71186405bb24c80cd08ee17b469114188dc9d010063bbd75629c47308061100502ff7ed11b93a0223b05ca1a44305ab2527c9d08ee17286910c166c949f33423b85ea1ac4605cb24c668088ef01938b6d5d44c940309013d7122f672c9319a11d82f50d62302dd92633404c770bd43588c0b76498cd0071dc2e50d222031199f27404477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b34Ok : Consistent target raw 6 v6b34 := chk6 (tab:=v6b34) (by decide +kernel)
def v6b35 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0x166629c8106fdf1f2740447732d4c72061bf767cc93a11dd66629c810701da0274044775998a72041bf76809d0111dc2f50883202e5929404e84770bd4230c80b964a4f93a11dc2f508c3202dd929404e84770bd43488c0b964a49d0111dc2f38883202e5926406684770bce230c80b96498f99a11dc2f50d22302dd92933400c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b35Ok : Consistent target raw 6 v6b35 := chk6 (tab:=v6b35) (by decide +kernel)
def v6b36d := ne 0x7b4ae1388e0500c20000000040000000e08205febd9bb252668476
def v6b36 := planBranch v6b36d v6b34 v6b35
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b36Ok : Consistent target raw 6 v6b36 := br6 (v:=v6b36d) (by decide +kernel) v6b34Ok v6b35Ok
def v6b37d := ne 0x2e50d222031191f33400c77
def v6b37 := planBranch v6b37d v6b33 v6b36
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b37Ok : Consistent target raw 6 v6b37 := br6 (v:=v6b37d) (by decide +kernel) v6b33Ok v6b36Ok
def v6b38 := nd 11 0x10ddecb7b63a8d0eb1782342f02f000 11 0x17a86b114176dd493a0223b996d638a20ddb74c7ccd08ee64b58e28c57eed293a0223b85ed1ac4505db74c668088ee9c5b6aa771c4ee4001220000000100000000c08f0d1c8d9db74c6684760b94358860bb64a4f99a11dc2e50d6220315d9f324e84770b94358880c4767cc93a11dc2e50d6220311e1f274044770b94358880c476809d0111dc2e50d6220311d9f27404c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b38Ok : Consistent target raw 6 v6b38 := chk6 (tab:=v6b38) (by decide +kernel)
def v6b39 := nd 11 0x1089e23665989b8eb1782342f02f000 11 0xbd43588a0c172989d0111dc2f50d6228311ba6274044770b94348860c464a5013a11ddc6b6d4e2399500e2408e05c4bda1374c6684760bda3588a0c16e98cd0031dd38adc5503a940309023817faf682dd319a11d82e50d2218305929404e84770b94358860c46498f99a11dc2e50d621830592640668477325ac71441bf64a4f93a11dcc96b1c5106edba93e4e8477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b39Ok : Consistent target raw 6 v6b39 := chk6 (tab:=v6b39) (by decide +kernel)
def v6b40d := ne 0xcb6b1c5106fd9263e668477
def v6b40 := planBranch v6b40d v6b38 v6b39
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b40Ok : Consistent target raw 6 v6b40 := br6 (v:=v6b40d) (by decide +kernel) v6b38Ok v6b39Ok
def v6b41 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0xcb6b1c5106dd92f4c66847732dac71441bb64bcf99a11dc2f50d62302dd92e4c6684770b94358860c476a4f93a11dc2e50d62182ed92e3e668477325ac59441bf76a4f93a11dcc96b1c510711ba93e4e84770bda3488a0c46ea49d0111dc2f388c320309ba63e6684770bd43588c0b764a5319a11dc2e50d22183119a93e4e8477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b41Ok : Consistent target raw 6 v6b41 := chk6 (tab:=v6b41) (by decide +kernel)
def v6b42 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0x2f68d22203120b7274044770b94348860c482c8f99a11dccb6b1c5106fdbb24c6684770bd4358880c476dc9d0111dc2e50d6218315db23e6684770b94358860c476c8f99a11dcc96b1c518afddb72740447732dac71441bf76c8f99a11dc2f388c3182e5bb24c6684770bd43588c0b966c9319a11dc2f608c3302edcb727404477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b42Ok : Consistent target raw 6 v6b42 := chk6 (tab:=v6b42) (by decide +kernel)
def v6b43d := ne 0x2f50d62282edcb327404477
def v6b43 := planBranch v6b43d v6b41 v6b42
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b43Ok : Consistent target raw 6 v6b43 := br6 (v:=v6b43d) (by decide +kernel) v6b41Ok v6b42Ok
def v6b44d := ne 0x2e50d22183119293e668477
def v6b44 := planBranch v6b44d v6b40 v6b43
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b44Ok : Consistent target raw 6 v6b44 := br6 (v:=v6b44d) (by decide +kernel) v6b40Ok v6b43Ok
def v6b45d := ne 0x2e50d6220305da027404477
def v6b45 := planBranch v6b45d v6b37 v6b44
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b45Ok : Consistent target raw 6 v6b45 := br6 (v:=v6b45d) (by decide +kernel) v6b37Ok v6b44Ok
def v6b46 := nd 11 0x10d9ec37a638af9302022be40451800 11 0x33d4c71c81b364a4f93a31dd66629c8106e5926274444775998a72062bb6e4e888031dd66629c8106ed99f274444775998a72041bb64809d1111dccf6a12c30ac949f33440c7733da84b0c2b252809d1111dd6628a5969c896c806136bda0261acc94a027463b19ed425861592640668888ee67b4eb61856498f99a20e3ba9659a9c53913b900c23d0ff84c359da027444476
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b46Ok : Consistent target raw 6 v6b46 := chk6 (tab:=v6b46) (by decide +kernel)
def v6b47 := nd 11 0x10cdcd33c5bca00fd9902342f02f000 11 0x64b4ee290176dc9cf98200ba715f4a2c72a4034987c917f2c66ea49cf980582b3b0c328edd3139e26601723da84b0c2b252809cf9805c2b6a12330eed0139f3040174e2a7458020b6b020367fcc94a0274e3b000007560df48bf9926406694764e21000156bc3712f66498f99a1258865212228eedb939e224017219a8488c3b7524e7889005c866a12230edd3199e224017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b47Ok : Consistent target raw 6 v6b47 := chk6 (tab:=v6b47) (by decide +kernel)
def v6b48d := ne 0x865212220ac949f333e4017
def v6b48 := planBranch v6b48d v6b46 v6b47
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b48Ok : Consistent target raw 6 v6b48 := br6 (v:=v6b48d) (by decide +kernel) v6b46Ok v6b47Ok
def v6b49 := nd 11 0x14a2654317a6dd58bab94b65c82f000 11 0x8b6a12330aecf93a9444017325a779460b752989d49e05da43514e23cb201a4c8a48bf96337524ea4f02cb78900514376dc9d19e200ba5ec291a625ba9274678802eb7b0a469896e98cd19e200badec291a61d9293e668cf02e479d8619436e98f99a13c0bb4959ccd13893716404880000000000004003011c6362d66e98cd09e0593936f6dadb1802713680638d144101718000000000000800600382ee5acdd319a13d42b6a12330eecf93a3304017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b49Ok : Consistent target raw 6 v6b49 := chk6 (tab:=v6b49) (by decide +kernel)
def v6b50 := nd 11 0x14d66bc79724ab5279f13264d42f000 11 0x19e3284e505ba6335678802eb2314640c36e9aacf12200b91ed4258615929415678802eda5392895e24b22404080004000000000003b5811db04264a50559e21944b695389c89b2201c40002000000000001daf4809021325282acf02c658c40514964a4fd59e240bb9e3100e5259264066acf10e658c40394964990559e244399ed284e605d9f335678802eda54f2711e1002c80004000000000002e43fa920427682acf10058c969d65202ecfd59e244017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b50Ok : Consistent target raw 6 v6b50 := chk6 (tab:=v6b50) (by decide +kernel)
def v6b51d := ne 0x12f6148d312dd313a9444017
def v6b51 := planBranch v6b51d v6b49 v6b50
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b51Ok : Consistent target raw 6 v6b51 := br6 (v:=v6b51d) (by decide +kernel) v6b49Ok v6b50Ok
def v6b52d := ne 0xc969de5182dd929273e6017
def v6b52 := planBranch v6b52d v6b48 v6b51
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b52Ok : Consistent target raw 6 v6b52 := br6 (v:=v6b52d) (by decide +kernel) v6b48Ok v6b51Ok
def v6b53 := nd 11 0x1011d33485d4a31171782342f02f000 11 0xc969de5182dd929ab3c40175918a32041b7669aacf1005c29531c3206cd9293f5678175918a72041b9649aacf1005cc969dc51831191fab3c4017090ed78862b364990559e21d38840000001000100000000a10fedfc109db7ab3c40165918a72041bb667eacf1005d64629c8106ed920ab3c401723da84b0c1b25ca4fd59e05c293b0c328add4d5273c4017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b53Ok : Consistent target raw 6 v6b53 := chk6 (tab:=v6b53) (by decide +kernel)
def v6b54 := nd 11 0x1251c3af05248d0eb1782342f02f000 11 0x166629c8106ecfd52540401774ceb938ba575858051909051a203230002000000000000890fe8409c9da0ab4042ba35909c879400b2090721e29c9d9fab404886325a779440c464a4fd59e05cc969de518305ba6ab3c40170a54c70c81c164a4fd59e05c243b5e218b0592641567887325a759460c4767eacf1005cc969d6518305d9fab3c40175918a32041b96e9aacf1005d64629c8106f9d9fab3c4017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b54Ok : Consistent target raw 6 v6b54 := chk6 (tab:=v6b54) (by decide +kernel)
def v6b55d := ne 0x164629c8082e592641567887
def v6b55 := planBranch v6b55d v6b53 v6b54
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b55Ok : Consistent target raw 6 v6b55 := br6 (v:=v6b55d) (by decide +kernel) v6b53Ok v6b54Ok
def v6b56 := nd 11 0x14b64b4387b4c0d0e9bf2c240c2f000 11 0x1d62a04e23ad201a4021ed385193c767ead010cea9d3a711e2402c8017db1037272c9355a02192f50d6230edd926ab4048874bce520cc3bb6e7ead01005dddaa74e2390805900000000800000004087f4616e4edbd5a0200b39d58ee9d38921b201e40004000000000001021fd081b93b6482ad010c97286b110776c8fd5a02443992342ca20d92f4c96ad010e97286b10c564b931fab4043bb67449c53912f84038826bd249ab676b0fd5a02192e5356220aed31f33568087
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b56Ok : Consistent target raw 6 v6b56 := chk6 (tab:=v6b56) (by decide +kernel)
def v6b57 := nd 10 0xd3af0a4a3475978468bc17800 10 0xa8138a9e53e4c640308f43fa33052767ead1100592f3948318ae5bb24d5680874bd43588c2b966c9355a021d2f50d6228f05ba6ab4040174b94358862c16698fd5a021d2e50d6218b05926415680874b94d58883c4767ead01005d2e5356220f05d9fab4040175998a72041bf767ead01005d2f3948320ae592641568087
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b57Ok : Consistent target raw 6 v6b57 := chk6 (tab:=v6b57) (by decide +kernel)
def v6b58d := ne 0x12f3948320add92641568087
def v6b58 := planBranch v6b58d v6b56 v6b57
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b58Ok : Consistent target raw 6 v6b58 := br6 (v:=v6b58d) (by decide +kernel) v6b56Ok v6b57Ok
def v6b59d := ne 0xeb1392a77464ce0901220000004000000000890601e6bd9d9f33568086
def v6b59 := planBranch v6b59d v6b55 v6b58
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b59Ok : Consistent target raw 6 v6b59 := br6 (v:=v6b59d) (by decide +kernel) v6b55Ok v6b58Ok
def v6b60d := ne 0x2fe5129c472100b20001000000000000e1d245fc109ba9ab3c4016
def v6b60 := planBranch v6b60d v6b52 v6b59
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b60Ok : Consistent target raw 6 v6b60 := br6 (v:=v6b60d) (by decide +kernel) v6b52Ok v6b59Ok
def v6b61d := ne 0xc96b16520eecf93a2244477
def v6b61 := planBranch v6b61d v6b45 v6b60
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b61Ok : Consistent target raw 6 v6b61 := br6 (v:=v6b61d) (by decide +kernel) v6b45Ok v6b60Ok
def v6b62d := ne 0xcb531c8106c97ac3e668477
def v6b62 := planBranch v6b62d v6b30 v6b61
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b62Ok : Consistent target raw 6 v6b62 := br6 (v:=v6b62d) (by decide +kernel) v6b30Ok v6b61Ok
def v6b63 := nd 11 0x11d60bb7f642b0d269ef3224cc4e000 11 0x567638650d926415cccf10e47b509618564990579e200ba725e4bc472480613eb027b6484c9320af3c43116d63903159263f5e78902e15b5091985767eb939e200ba710800003c1bbb96b374d7cc818ecb3314e40836ec9355a2200baccc539020ddb23f5688802e67b509618564a4fd5a2200ba9d4e4a707a100b26dfb40cc1499293f5688165329c9388e0a101026d6f684014992641568886
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b63Ok : Consistent target raw 6 v6b63 := chk6 (tab:=v6b63) (by decide +kernel)
def v6b64 := nd 10 0x3f1e4f35b5e7986dbd57d0128c00 11 0x11ed4244615bac4d6e78802e17290910c364a529fb73c0b85ca4244415da53f6e78802e67b50961856498fd7a2200b996d3bca2060b24c7ebcf02e65b4ef28c16ec93579e200b996d3b8a305db23f5e78802e159d8619456e9ab999e200b99e8284e5059293f5cccf02e159d8619456e9ab939e200bb004e2bf97f931900c261e64dfc909ba6af3c4016
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b64Ok : Consistent target raw 6 v6b64 := chk6 (tab:=v6b64) (by decide +kernel)
def v6b65d := ne 0x17c2724e238a100e26d6205ec9099293f5e7816
def v6b65 := planBranch v6b65d v6b63 v6b64
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b65Ok : Consistent target raw 6 v6b65 := br6 (v:=v6b65d) (by decide +kernel) v6b63Ok v6b64Ok
def v6b66 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0x16f6200a306dd626b93c401773d0202883b258a4fdc9e05d6e1200a206ed61fb93c401733c6509ca0b74c96e4f1005ccf41427282c94a53f72781773c6509ca3b24c9505c9e21ccf19427282dd4dc273c401733c6509ca0b74d70ccf1005ccf41427282c949fb8667817325a771460bb4a7ee4f1005ccf69427302ecfdc333c4017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b66Ok : Consistent target raw 6 v6b66 := chk6 (tab:=v6b66) (by decide +kernel)
def v6b67 := nd 11 0x109de4b2458c9a0f19782342f02f000 11 0x65b4ef288164bd365333c0b992d3aca305fa6ca4e78802ea397a2724e24ee400e254401ddcb49ba6ca66781623ce230cc2bb4b949cf1005d2e4356528eef39f263044774e2a58580208087f5f70e4ecfd9aa200b0000001d7edefd09ba6b154401633c6509ca0b74d8cccf1005ccf41427282c949fc66678174b94358862b25898fdca021d6e1200a206f9d9fb93c4017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b67Ok : Consistent target raw 6 v6b67 := chk6 (tab:=v6b67) (by decide +kernel)
def v6b68d := ne 0x19fb3e4e2cf49c80412619229611cc97293f727817
def v6b68 := planBranch v6b68d v6b66 v6b67
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b68Ok : Consistent target raw 6 v6b68 := br6 (v:=v6b68d) (by decide +kernel) v6b66Ok v6b67Ok
def v6b69d := ne 0x8e52122186c97293f6e7817
def v6b69 := planBranch v6b69d v6b65 v6b68
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b69Ok : Consistent target raw 6 v6b69 := br6 (v:=v6b69d) (by decide +kernel) v6b65Ok v6b68Ok
def v6b70 := nd 10 0x3d4ddb18a4a3475978468bc17800 11 0x8e52162186c976a3e66781732da779440b7d498f999e05c8f52162306df526324e78174e2d4854014501187572566fa93199e058cf19427282dd366b84c40174bcec30ca3b74d96e131005d2f388c328ac93653f70c81723cec30ca2b74d9c9cf1005c8f388c3286c93673e667817325a759460bf77989cf1005c8e388c330aedbe6273c4017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b70Ok : Consistent target raw 6 v6b70 := chk6 (tab:=v6b70) (by decide +kernel)
def v6b71 := nd 10 0x3e6e232aa4a3475978468bc17800 11 0x22dac32083b74c66709911dc8f6a12c30ac94a0333a4477325a779460bfdc989cf1005d38b006923814030901007772d2dcdd3199e0582f5212230adf629273c40170bd48488c2b7d898ccf1005c2e52122187b19293e6678170b94848861ec64990199e21d2f5216230edf526b84c40174b94858862b2d498fdc3205cc969de5182fdbea273c4017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b71Ok : Consistent target raw 6 v6b71 := chk6 (tab:=v6b71) (by decide +kernel)
def v6b72d := ne 0xcb69de5102c97ea3e667817
def v6b72 := planBranch v6b72d v6b70 v6b71
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b72Ok : Consistent target raw 6 v6b72 := br6 (v:=v6b72d) (by decide +kernel) v6b70Ok v6b71Ok
def v6b73 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0x2653565292ed013a2224477305ac71462b76498cd0911dcc16b1c520eedb93a0224477305ac71462bb647ccd0911dcc16b1c518ac949f3342447722dac32062b96e98cce911dc8b6b0c818add9a6333a447709848014c3b96498cce911dc8b6b1c820eedb999d200c7722dac72062bb667ccce911dc261200520eed920333a4477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b73Ok : Consistent target raw 6 v6b73 := chk6 (tab:=v6b73) (by decide +kernel)
def v6b74 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0xcb6b1c518aed91f3342647733da84b0c2b252809d0991dc0b6b1c818ac93203342647733da809cc2bb3e649d0991dcce6a12730eed013a1304477325ac59483bb3e4e809991dcc969dc520711b939d300c7732da771481bb6e6674c031ddcf18807292c9320333a5c77325ac71462b2527c9d0951dc016b1c518ac931f33424c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b74Ok : Consistent target raw 6 v6b74 := chk6 (tab:=v6b74) (by decide +kernel)
def v6b75d := ne 0x26535e520ec94a027464477
def v6b75 := planBranch v6b75d v6b73 v6b74
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b75Ok : Consistent target raw 6 v6b75 := br6 (v:=v6b75d) (by decide +kernel) v6b73Ok v6b74Ok
def v6b76d := ne 0x16f6148a312dd4999d200c77
def v6b76 := planBranch v6b76d v6b72 v6b75
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b76Ok : Consistent target raw 6 v6b76 := br6 (v:=v6b76d) (by decide +kernel) v6b72Ok v6b75Ok
def v6b77d := ne 0xc969d65182fdde5273c4017
def v6b77 := planBranch v6b77d v6b69 v6b76
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b77Ok : Consistent target raw 6 v6b77 := br6 (v:=v6b77d) (by decide +kernel) v6b69Ok v6b76Ok
def v6b78 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0xcb69de518add7a6334274770bda3588c0b75c98cd09d1dc2f68d62302dd626334274770bce230ca0b74c80cd09d1dcc96a16520eecf93a1344477325ac71462c16e989d0991dcc96b16518b11d9f27426477325ac59462c1767c9d0991dcc96b1c518add9292742647732dac71462b76498cd0991dcc96b1c518b1191f27426477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b78Ok : Consistent target raw 6 v6b78 := chk6 (tab:=v6b78) (by decide +kernel)
def v6b79 := nd 11 0x10ddecb7b63a8d0eb1782342f02f000 11 0x1329ab294976809d19e223b99e3404e515ba6324e84f8ee40b58641056e98cd19c063badec4014625ba633427818eee355c38e4e24de5401220000000000001000c0870ddc319ba633427c7673d02028a4b252809d09f1dc261200520ec9320334674775b84802883b24c80cd09f1dccf6a02730aecf9927427c775b848028a1bb404e84f111dccb69de518afdba633427477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b79Ok : Consistent target raw 6 v6b79 := chk6 (tab:=v6b79) (by decide +kernel)
def v6b80d := ne 0x2f388c3202e5ba633427477
def v6b80 := planBranch v6b80d v6b78 v6b79
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b80Ok : Consistent target raw 6 v6b80 := br6 (v:=v6b80d) (by decide +kernel) v6b78Ok v6b79Ok
def v6b81 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0xcb18807292c94a0ab384c7723da84b0c2b25282ace0f1dd2653565292ed0559c2444775bc48028c3b76498cd1a11dd6f1200a286edb93a34044775b84802883bb647ccd1a11dd6f6140d30ec949f3346847773d02028a4b252809d1a11dd6e1200a20ec9320334684775b848028a4bb3e649d1a11dd6e1200a286ed013a3404477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b81Ok : Consistent target raw 6 v6b81 := chk6 (tab:=v6b81) (by decide +kernel)
def v6b82 := nd 11 0x150a7240474cd212f9782342f02f000 11 0x33c6509ca1b2527ccd5a11dccf6a12c30ac94a0ab40447773a9c565a7227900920002000000000000ed7a404850992941568476325ac71462b2527ead0131dccf6942730aecf99ab40447777ab1de027226f2a00910000002000000000488784e218cecf99ab423b2c773ab35389364401020002000000000000b90fe848109da0ab404476325ac59483bb3f56809111dcc969dc520711bd59c200c775918a72062bb7356708031dccf19427286dd499ab380c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b82Ok : Consistent target raw 6 v6b82 := chk6 (tab:=v6b82) (by decide +kernel)
def v6b83d := ne 0x8b530c828edd4d59c240c77
def v6b83 := planBranch v6b83d v6b81 v6b82
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b83Ok : Consistent target raw 6 v6b83 := br6 (v:=v6b83d) (by decide +kernel) v6b81Ok v6b82Ok
def v6b84d := ne 0x26535e520ec94a027467c77
def v6b84 := planBranch v6b84d v6b80 v6b83
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b84Ok : Consistent target raw 6 v6b84 := br6 (v:=v6b84d) (by decide +kernel) v6b80Ok v6b83Ok
def v6b85 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0x8f6a12c30ac94a0af380c7733c6509ca1b74c66b4e031dc26535e220ec949fab4640175998a72041b24c82ad11121c2653562292ecfd5a22240175998a72041be767ead0111dccf531c7206cd9293f5684775998a72041b9649aad0111dd66629c818aedbd5a0200c775998a72041bb667ead0111dd66629c8106ed920ab404477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b85Ok : Consistent target raw 6 v6b85 := chk6 (tab:=v6b85) (by decide +kernel)
def v6b86 := nd 10 0x3f1e4f35b5e7986dbd57d0117800 11 0x12d62ca315d9fae4e8088ee678ca1390384dd3579c063b996d3bca30e0b74d5e7018ee65b4ef28c36ec94d79c063b996d3b8a30e2323f5e7018ee678ca1398376deb999c063b996d3b8a40ddb7af384018ee678ca139436ea6b999c063b99e3284e50dba9ae4e7018eeca5942714e44ee40309878917fa426ea6bce031d9cf18807292c94a0ae667477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b86Ok : Consistent target raw 6 v6b86 := chk6 (tab:=v6b86) (by decide +kernel)
def v6b87d := ne 0x8b6b0c820edd3579c240c77
def v6b87 := planBranch v6b87d v6b85 v6b86
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b87Ok : Consistent target raw 6 v6b87 := br6 (v:=v6b87d) (by decide +kernel) v6b85Ok v6b86Ok
def v6b88 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0x12b61483312ecfd5a130401733da80b0c1b24c7eb99a121ccf1a027207099263f5e847733c6809c81b7649ab99a11dccf1a027306ed91fae66847733c6509ca1b2527eb99a11dccf19427286c949fae4e847733da84b0c2b2527ebd0031dccf6a02c306c9320ae66847733da84b0c2b24c82bd0111dccf69d6c30ac931faf401c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b88Ok : Consistent target raw 6 v6b88 := chk6 (tab:=v6b88) (by decide +kernel)
def v6b89 := nd 10 0xf7337b663475978468bc17800 10 0x2f388c3282dd31fb6668477544a993927127720071004b86e65acdd35b33423b05e71186605da53f6e8088eea95512714e44be100e2100f0bccbd9d9fb666847673d0201ca4b25282e139f1ddcf40807292c94a0b64e7c772254779461b74d70cce031dc8951dc5186ecfdc33380c770b94358880bb5c7edce031dc2e68d22302dd4a5b7380c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b89Ok : Consistent target raw 6 v6b89 := chk6 (tab:=v6b89) (by decide +kernel)
def v6b90d := ne 0x12b3948328ec9320ab426087
def v6b90 := planBranch v6b90d v6b88 v6b89
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b90Ok : Consistent target raw 6 v6b90 := br6 (v:=v6b90d) (by decide +kernel) v6b88Ok v6b89Ok
def v6b91d := ne 0xcf6a027306ecfd7324e8477
def v6b91 := planBranch v6b91d v6b87 v6b90
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b91Ok : Consistent target raw 6 v6b91 := br6 (v:=v6b91d) (by decide +kernel) v6b87Ok v6b90Ok
def v6b92d := ne 0xcf6942c306c97293f568477
def v6b92 := planBranch v6b92d v6b84 v6b91
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b92Ok : Consistent target raw 6 v6b92 := br6 (v:=v6b92d) (by decide +kernel) v6b84Ok v6b91Ok
def v6b93d := ne 0xc96b1c520eedb93a1304477
def v6b93 := planBranch v6b93d v6b77 v6b92
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b93Ok : Consistent target raw 6 v6b93 := br6 (v:=v6b93d) (by decide +kernel) v6b77Ok v6b92Ok
def v6b94 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0xcf1a027286c931fb866847733da509cc2bb3f709d0111dd6f6a00a306dd355a13c401773d02028a4b2527ead09e05d6e1200a286ecfd5a13c40170b94348860b25ca4fdba11dc2e50d62182c97263f6e84770bd43588c0b7589add0111dc2e50d62202ed49fb64e84770b94358880bb4c7ed99a11dc2e50d22182c94a53f6e8477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b94Ok : Consistent target raw 6 v6b94 := chk6 (tab:=v6b94) (by decide +kernel)
def v6b95 := nd 10 0x3e3e1727b266b75978468bc17800 11 0xb7150051016499055a3404384ca6ac4525d9fab4680802e17286910c164b949fbb423b85ca1a444059293f74cd08ee17286b1141767ee99a0223ba71764ef47240248403c2372f6767ee99a11d96f6a00a306dd355a33c401773d02028a4b2527ead19e05d6e2a00a202c9320ab4678875b848028a1bb3f568cf1005ccf1942728add35c27404477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b95Ok : Consistent target raw 6 v6b95 := chk6 (tab:=v6b95) (by decide +kernel)
def v6b96d := ne 0xcf19427286c949fb84e8477
def v6b96 := planBranch v6b96d v6b94 v6b95
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b96Ok : Consistent target raw 6 v6b96 := br6 (v:=v6b96d) (by decide +kernel) v6b94Ok v6b95Ok
def v6b97 := nd 10 0x3e2e1326b223475978468bc17800 11 0x33da501cc0bb3f5eacf1005c2e1200530ae5926c86674770b94358860b25c98fe2a11dc2f68d62302dd36233400c774e2db5c68e5008200860dccb59ba6c46684760b94358880b24c83119a11dc2f68d62302dd726c5380c770acec30ca3b74d5e7cc1005ccb69de5182c949faf3e60170acec70ca2b24c82bcf9821c2f388c3282dd35f33380c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b97Ok : Consistent target raw 6 v6b97 := chk6 (tab:=v6b97) (by decide +kernel)
def v6b98 := nd 10 0x3f1d3af0a4a3475978468bc17800 11 0x1cd1ac4605ba6ce667018eec758e31b4e249e40309d4803772d26e9b3999d1d8cf19407282dd35cab3c401733d0501ca0b2527ee559e05dcf19407292c9320b956788733da501cc0bb3f72acf1005c0e68d62282ed2e533380c7733da84b0c1b24c82bd5a021ccf6a12c30aecfd7ab40401733c6501ca0b74d5eacf1005ccf41407282c949faf567817
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b98Ok : Consistent target raw 6 v6b98 := chk6 (tab:=v6b98) (by decide +kernel)
def v6b99d := ne 0x1cf19407292c9320af567887
def v6b99 := planBranch v6b99d v6b97 v6b98
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b99Ok : Consistent target raw 6 v6b99 := br6 (v:=v6b99d) (by decide +kernel) v6b97Ok v6b98Ok
def v6b100d := ne 0x26535e220ec949fab468017
def v6b100 := planBranch v6b100d v6b96 v6b99
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b100Ok : Consistent target raw 6 v6b100 := br6 (v:=v6b100d) (by decide +kernel) v6b96Ok v6b99Ok
def v6b101 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0x16e1200a286ecfdcab404017325a759462bf77949d0111dccb6b1c5106c97a6ca668477325a759441bb5394f93a11dc2e50d22182c94a5ca4e84770bd8230cc0bb4b949d0111dc2f608c3302ef29f324e84774bd85234c2b253a10139f1dd2f6148d30ac94e7404e7c775bd88034c2b24d9d0199f1dd6e3b5e518ac9826ce667477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b101Ok : Consistent target raw 6 v6b101 := chk6 (tab:=v6b101) (by decide +kernel)
def v6b102 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0x16f6200d30ac97a6ce6684774bd85034c3bb5f9c9d0111dd2f6140d30aed4e73e4e84770b94348860b25297393a11dc2f388c3282c9325ce6684770bd4220ca0b2539d013a11dc2f38883282c9367406684770bd8230cc0bb4b9c9d0111dc2f608c3302ef39f324e84770bd8220cc0bbce809d0111dd6f6a00a306dd35cab404017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b102Ok : Consistent target raw 6 v6b102 := chk6 (tab:=v6b102) (by decide +kernel)
def v6b103d := ne 0x16e2a00a202c9320b9568087
def v6b103 := planBranch v6b103d v6b101 v6b102
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b103Ok : Consistent target raw 6 v6b103 := br6 (v:=v6b103d) (by decide +kernel) v6b101Ok v6b102Ok
def v6b104 := nd 10 0x3f4e5b38b6a7c75978468bc17800 11 0xe68d22302dd4e5b64c0c77038e348860b2539505b271dc2f388c3302ef29fb6640c775b8a802880b24c82f55a021d6e1200a286ecfdeab4040177e29c5f83ef2720104621a1135193f779c9d0111dc2f508c3202dd929ce4e84770bce230c80b7649b399a11dc2f608c3302edbe7274044770bce230cc0bb659cf99a11dd2f6140d30ac98a9ce4e8477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b104Ok : Consistent target raw 6 v6b104 := chk6 (tab:=v6b104) (by decide +kernel)
def v6b105 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0x12f6148330eef39fab4040170bd4230ca0b2539cfdd271dc2f388c3282c93673f74cc770bd8230cc0bbce7ee93111dd2f6148330eef29fab4040174bd85234c2b24da10559e21d2f6148d30ac9367415678870bce230ca0b74d9ed93111dc2f50883282c94e7416c9c770bd4230ca0b2539cfdb271dc2f38883282c9367416ccc77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b105Ok : Consistent target raw 6 v6b105 := chk6 (tab:=v6b105) (by decide +kernel)
def v6b106d := ne 0x2f388c3282c93673f6ccc77
def v6b106 := planBranch v6b106d v6b104 v6b105
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b106Ok : Consistent target raw 6 v6b106 := br6 (v:=v6b106d) (by decide +kernel) v6b104Ok v6b105Ok
def v6b107d := ne 0x12f6140d30ac97a9ce4e8477
def v6b107 := planBranch v6b107d v6b103 v6b106
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b107Ok : Consistent target raw 6 v6b107 := br6 (v:=v6b107d) (by decide +kernel) v6b103Ok v6b106Ok
def v6b108d := ne 0x16e3b5e518ac97a6ce667477
def v6b108 := planBranch v6b108d v6b100 v6b107
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b108Ok : Consistent target raw 6 v6b108 := br6 (v:=v6b108d) (by decide +kernel) v6b100Ok v6b107Ok
def v6b109 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0xcb69de5186dd7ea33380c770bda3588c0b75da8cce031dc2f68d62302dd66a33380c775b8ed79462b7d4990199d1dccf19407282dd365b954401773c6501ca3b24d9505caa21ccf69407302ef29fb95440174bd8520cc2bbca7edd51005cc96b1c5107119693e4e84770bce220ca0b24d9d062331dd2f394c328ac9325cf568087
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b109Ok : Consistent target raw 6 v6b109 := chk6 (tab:=v6b109) (by decide +kernel)
def v6b110 := nd 11 0x1071df360604a91231e831441053000 11 0x2e50d62182cb529416c9c770b94358860b2d49905b331dc2e50d62202ef520b64c4477325ac79462bf6fa89d0111dc2e50d62182c976a3e6684770bd43588c0b759a89d0111dccb6b1e5106df5263e6684770bd43588c0b7d498c93a11dd38b0815005140870d5c959bea4c6684760b94358880bbd47cc93a11ddcd3994e2e609c804100b4b524284c93674172a887
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b110Ok : Consistent target raw 6 v6b110 := chk6 (tab:=v6b110) (by decide +kernel)
def v6b111d := ne 0xcb69de5186fdbea33380c77
def v6b111 := planBranch v6b111d v6b109 v6b110
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b111Ok : Consistent target raw 6 v6b111 := br6 (v:=v6b111d) (by decide +kernel) v6b109Ok v6b110Ok
def v6b112 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0xf38883202cb526ce80cc775b98d79461b2d49b39f331dc0f60883302ef567404c447723c6501c80b7d49ae551005c8f41407202cb5293f72a81723c6501c83b2d49905caa21c8f69407302ef51fb9544017039a3588c0b7d49b299031dc0e38d62102cb526ca80cc774bd85208c2b7d49add51005c8f6a12c306cb5a93f567817
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b112Ok : Consistent target raw 6 v6b112 := chk6 (tab:=v6b112) (by decide +kernel)
def v6b113 := nd 10 0x3d5d3af0a4a3475978468bc17800 11 0x196d6390315dec3e668018eeaf1390bc0184443c2774e677b0f99a11d966629c8106ef620274044770b8e378860c1d8990199d1dc2f389c3202e76264066747732da779461b7d8a4cce031dc8b6b1c818ae762633380c7732da771461c4d87ccce031dc2e38de2182cf6264066747722dac72062bbd880cce031dd2e635e518adf526ce4c4477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b113Ok : Consistent target raw 6 v6b113 := chk6 (tab:=v6b113) (by decide +kernel)
def v6b114d := ne 0xf50883202cb529ce809c77
def v6b114 := planBranch v6b114d v6b112 v6b113
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b114Ok : Consistent target raw 6 v6b114 := br6 (v:=v6b114d) (by decide +kernel) v6b112Ok v6b113Ok
def v6b115d := ne 0x2f50d62302df526b6640c77
def v6b115 := planBranch v6b115d v6b111 v6b114
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b115Ok : Consistent target raw 6 v6b115 := br6 (v:=v6b115d) (by decide +kernel) v6b111Ok v6b114Ok
def v6b116 := nd 10 0x3d5ddf19aee5d75978468bc17800 11 0x192d638a315bec524e8088ee17286f10c167b149f27423baccc539020dcec4c4e8088ee65b58e28c56fb1319a0223b996d6390315bec4c668018eeb75388bc0185021c3774e66fb1319a11d8cb6b1c5107b19293e6684770b94378860ec64a5013a11dcc96b1c518b1361f2740447733c6809c81b3d898f99a11dccb6b1c8107b192640668477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b116Ok : Consistent target raw 6 v6b116 := chk6 (tab:=v6b116) (by decide +kernel)
def v6b117 := nd 10 0x3e8e2b2cb3a70849b4468bc17800 11 0xcb69de5186ff72633380c7733d4c71c81ed64a4f93a31dd6e1200a18bb59263e668c775b84802881bbda7c9d1111dc2e50d22183136a93e4e84770b94358860bbdaa4f93a11dc2e50d62182ef6a63e668477794ec9388e5940388443c3362f677b4f99a11d8c16b1c5107b19263e6684870b94378860c4d8a4f93a11dc2e50de2183076293e4e8477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b117Ok : Consistent target raw 6 v6b117 := chk6 (tab:=v6b117) (by decide +kernel)
def v6b118d := ne 0xcb6b1c5107076263e668477
def v6b118 := planBranch v6b118d v6b116 v6b117
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b118Ok : Consistent target raw 6 v6b118 := br6 (v:=v6b118d) (by decide +kernel) v6b116Ok v6b117Ok
def v6b119 := nd 10 0x3acd3af0a4a3475978468bc17800 11 0xc969de5183b9ba6ab3c40170b94d78862ec64a4fd5a005c2f3948320bb1926415680870bce520cc3bbd87ead01005c0f39483206cb526ce82a88703985208c2b7d49b2d51005c0f41483206cb529ca7ea817038e358841b2d49b2a0aa21c0f6148330aef5653f5440170bce230c60ef6ec9319a11dc2f608c3302ef7b727404477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b119Ok : Consistent target raw 6 v6b119 := chk6 (tab:=v6b119) (by decide +kernel)
def v6b120 := nd 10 0xd3af0a4a3475978468bc17800 10 0xbce230c80ef6e98cd09d1dc0e68d62302dd3673342747733d0501ca1b7535eace031dccf1942728add3573342747732da779481b7535e74c031dd6e3b5e520ec94a0af3a64770254779482b74c66ad09d1dc0653565292ed055a13844775bd88028c4b74c668d09d1dd6f6200a312dd319a13a4477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b120Ok : Consistent target raw 6 v6b120 := chk6 (tab:=v6b120) (by decide +kernel)
def v6b121d := ne 0xcf19407203b9ba6b9544017
def v6b121 := planBranch v6b121d v6b119 v6b120
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b121Ok : Consistent target raw 6 v6b121 := br6 (v:=v6b121d) (by decide +kernel) v6b119Ok v6b120Ok
def v6b122d := ne 0xcb69de5187b9ba6333c0c77
def v6b122 := planBranch v6b122d v6b118 v6b121
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b122Ok : Consistent target raw 6 v6b122 := br6 (v:=v6b122d) (by decide +kernel) v6b118Ok v6b121Ok
def v6b123d := ne 0xcb6b1c518aef61f33404477
def v6b123 := planBranch v6b123d v6b115 v6b122
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b123Ok : Consistent target raw 6 v6b123 := br6 (v:=v6b123d) (by decide +kernel) v6b115Ok v6b122Ok
def v6b124d := ne 0x12f3948328ac936741568087
def v6b124 := planBranch v6b124d v6b108 v6b123
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b124Ok : Consistent target raw 6 v6b124 := br6 (v:=v6b124d) (by decide +kernel) v6b108Ok v6b123Ok
def v6b125d := ne 0x2f508c3282dd49fb64e8477
def v6b125 := planBranch v6b125d v6b93 v6b124
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b125Ok : Consistent target raw 6 v6b125 := br6 (v:=v6b125d) (by decide +kernel) v6b93Ok v6b124Ok
def v6b126d := ne 0xc96b1c518ac931fab444887
def v6b126 := planBranch v6b126d v6b62 v6b125
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b126Ok : Consistent target raw 6 v6b126 := br6 (v:=v6b126d) (by decide +kernel) v6b62Ok v6b125Ok
def j7 := hybridNode acts v6b126 db30 6
theorem chk7 {tab : MapTree PlanNode} (h : tab.all j7=true) : Consistent target raw 7 tab := hybridLevel (T:=target) (raw:=raw) (k:=6) (db:=db30) (acts:=acts) (prev:=v6b126) (tab:=tab) v6b126Ok db30Ok h
theorem br7 {v l r} (h : j7 v=true) (hl : Consistent target raw 7 l) (hr : Consistent target raw 7 r) : Consistent target raw 7 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=6) (db:=db30) (acts:=acts) (prev:=v6b126) v6b126Ok db30Ok h hl hr
def v7b0 := nd 12 0xb68a6c9458427506084d93e731a1f610d000 12 0x9c5392f75224e32200991031befa5a8dd325273c40174e4d2144b505709c4d281ae0249041043490204f3605245fcb59ba9273c4016690a3d48a725ee59249408100149a203e30000000000001000ec6178d8b41ba6404e78802ece538ab851e4f25b5320004a42000000000000001008cabc96b374c649cf1005da4ace668bdd38978082812090412424d020503604615fcb59ba6333c4016554cf1a22f7686d09389f0c37906da75b0c42da205030000000040000000ec6205fcbf99293e66781651ac3148a8f51c9c5391f596cb622d1003030000800000000000e04761f8b59ba6273c48802ecf138a721d482092407c80000000000001003bdec17f03e64a4f939e080ba71664b997ba722c862651040486e8cc63f17f324c7cccf1205d5fb394e29c982a963504830b4480006062000000000000001300ca7c97f3b3e649cf1005da0a714e439264901620000010000000000bc0f7bfc0f9d9f273c58802ebbd8629660a9c8b196d3611012180004000000000005c03b0fc5fcecf939e244017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b0Ok : Consistent target raw 7 v7b0 := chk7 (tab:=v7b0) (by decide +kernel)
def v7b1 := nd 12 0x8177b274d6e868358752244532322711a000 12 0x1872715dec159e286356165120808ccf0b5eef23076bcf939e200b85ca424431592c4c94fcf1006164628c8106dd6263e4e788030472909110564b931f333c40182394848882b25c98f939e200c2f46029c548927815400078a0000000000000003015df492966eb13139e200b91ca424441592c4c7cccf10061873546089c53928636ac4c2400202935c6f7924af9dac3e4e78802ec0d7ba71690a44b0a49964a2902080e4c0000000002000003815914f2166ea53139e200ba71678cc97b93f30e15407880000000100000003f19854f23e64a531f333c0ba71690c1548a722c2994114404860000000000400001f8caf379083f4c7c9cf1005d38b3c4e4c1543164985a252201018980000000010000007e33209e47ced49f273c4017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b1Ok : Consistent target raw 7 v7b1 := chk7 (tab:=v7b1) (by decide +kernel)
def v7b2d := ne 0x47290911457698f99273c4018
def v7b2 := planBranch v7b2d v7b0 v7b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b2Ok : Consistent target raw 7 v7b2 := br7 (v:=v7b2d) (by decide +kernel) v7b0Ok v7b1Ok
def v7b3 := nd 11 0xde5a36d6c977b0dcd871db25e32832800 12 0x2f76a29c5ae928679b20364c0248bf97f3764a49cf1005c8f388c328add926404e788030a3946a71518d49391a28934c6d1002c360577cd8b59bb34c4e78802ed9977a71524a51391a4d261688088c0000000000000802c13def623e78ecf939e200baf7570b39389213ab042010930030afe5fcdd926333c401723d48488e3b764989cf12200c11ca42444159b24c7cccf100618633960ad05a92713492d3840ac88ca048023180000000800000005007befe5fcedb939e200b30559c9c478621500648c0185ff2fe76c8f999e200b91ca424451ddb23e4e78910060c969d65182fd7a63e4e788030172909118564bd325273c4018
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b3Ok : Consistent target raw 7 v7b3 := chk7 (tab:=v7b3) (by decide +kernel)
def v7b4 := nd 11 0x1cdf696179fd2661a31b56c94496800 11 0x325a779460bf6e98f939e200c11ca42444160b34c7c9cf10061672e64e2bdc95fc7f240749603857f2fe82c931f333c0ba83606c1538b352c05349a4480006060040000000000001c02afb79083f6e989cf1005cc969de5182fd9263e4e78803064b4ef28c176dd31f273c40186bec1538b5268258882c30922080c0c0000000400000003807df4f23e76dd3139e200b91e76186515cb74c7c9cf100608e5212220aed9263e667880309c9b4305528d69389a2a1c61b6d1203030020000000000000b00d7bbc8c1fbb3e4e78802ecd546a8e4e2a3d391a9a492e08d244801c980000000100000007028be6c5a0e5ba6273c4017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b4Ok : Consistent target raw 7 v7b4 := chk7 (tab:=v7b4) (by decide +kernel)
def v7b5d := ne 0x479d8619456ecd31f273c4018
def v7b5 := planBranch v7b5d v7b3 v7b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b5Ok : Consistent target raw 7 v7b5 := br7 (v:=v7b5d) (by decide +kernel) v7b3Ok v7b4Ok
def v7b6d := ne 0x4e2a357ba9126caa800b1323abede420dd7a6273c4017
def v7b6 := planBranch v7b6d v7b2 v7b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b6Ok : Consistent target raw 7 v7b6 := br7 (v:=v7b6d) (by decide +kernel) v7b2Ok v7b5Ok
def v7b7 := nd 11 0xbdd4e651bba6aabc145a263825707b800 12 0x2726890e18abdc4e26b0b2880004260000000080000001dac480917f325280cce031dd63a715869c8996f390172110adbd4bd1da53e667018eef19790b0900385d58385a2fe64990199c263bc114e29c872c13202c40000020000000001eac1fe817f324c80cce0d1dcc969de5182fdbb24c4e788030479c46190572dd926273c4018325a779460b764bd3139e200c11ca424441623b4c7c9cf100608e5212220b05da63e4e78803064b4eb28c17eed31f273c401823d48488e2b764a53139e200c28351cc0d3892eb44280c90200000000000000740ba2fe5a10dba6273c4017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b7Ok : Consistent target raw 7 v7b7 := chk7 (tab:=v7b7) (by decide +kernel)
def v7b8 := nd 12 0x98f86776770265355740d3582350f2000 11 0xbd43588e0b75298c939c063c3005d4ae17fa712c4084912ca2492880fcc0000000100000003871b14f2166ea53199c063bb164e4c5579128e09500008880000000100000003f58314b23e64a5320333a3b916d6390315da64a7ccce031e1752e84e43aa9aa240708078b7752d46e992999c063bc42882ae13893616a4100788000000010000000207491793d66ea4c939c063bc3e686b7d8bb445709c4f301249216b0929a009000a460000000080000001c3848bf96b3752667018ecae138c1c4e44aa77480b930e920fc7acdd4939c240c775bee5138aea4e4b9cd252b6944d0202f30000000000001000d5e0d8d8b41ba640667018ef01d8ba71640e5173a723c872716aa08d124924812cc000000000000400355837772d06e990199d1d9902714e43accb29200f9000000000000008040f06eee5acdd3192d380c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b8Ok : Consistent target raw 7 v7b8 := chk7 (tab:=v7b8) (by decide +kernel)
def v7b9d := ne 0xae138aff1c010c4200f130e370fc5acdd3199c240c77
def v7b9 := planBranch v7b9d v7b7 v7b8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b9Ok : Consistent target raw 7 v7b9 := br7 (v:=v7b9d) (by decide +kernel) v7b7Ok v7b8Ok
def v7b10 := nd 11 0xbdb62291cbe8b2d016da0734432832800 12 0x2e50d22202c97293e667018f017a86b11c16eb93139c200c780bda3488e0b758a49ce10063c116a6190315bac4c7ccce031e02e50d62202c972640667088f0f3603c224e4bc8b110ca0d1200018180100000000000006ab06a8257cc9726406674770bda3588e0b75898cce10063c2da4e2b75752722d331924b4480acd071ff412966eb13199c063b85ca1ac440592c4c80cce111e209ad45b49c9603733514111a200486aad3fa095f3258990199d1dd64629c818aed6253f384018f0b2314640c57eb0f939c200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b10Ok : Consistent target raw 7 v7b10 := chk7 (tab:=v7b10) (by decide +kernel)
def v7b11 := nd 11 0x1125c6b28586978fc99425e32832800 11 0x1e84194e49c567b7335118401002130000002000000000d56cdf488e19304c80cce8ef06538af24e44957325501e25568df9c8c192f4c80cce8ee64b4ee290376bd2939c200c780b94348860b25ca529f9c063c11ed639061592e4c94fce031e02e50d22182c96294a7e7018f017b46911c16eb94939c200c7823da80b0e2b75c98f999c063c05c71ac430592c4c9504e111e02f50d62382dd726324e7018f017b46b11c16eb93199c200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b11Ok : Consistent target raw 7 v7b11 := chk7 (tab:=v7b11) (by decide +kernel)
def v7b12d := ne 0xb696e2715d4bfd391a56ec6d249329101c9801000000000000060e36a8252cdd72633380c77
def v7b12 := planBranch v7b12d v7b10 v7b11
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b12Ok : Consistent target raw 7 v7b12 := br7 (v:=v7b12d) (by decide +kernel) v7b10Ok v7b11Ok
def v7b13d := ne 0x17286b114176b8f939c200c78
def v7b13 := planBranch v7b13d v7b9 v7b12
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b13Ok : Consistent target raw 7 v7b13 := br7 (v:=v7b13d) (by decide +kernel) v7b9Ok v7b12Ok
def v7b14d := ne 0x191b5251cce546a713680112a9c6110191b00f22fe5fd05ba6273c4017
def v7b14 := planBranch v7b14d v7b6 v7b13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b14Ok : Consistent target raw 7 v7b14 := br7 (v:=v7b14d) (by decide +kernel) v7b6Ok v7b13Ok
def v7b15 := nd 11 0xafd4665a3df6f4b353420333c4e46a000 12 0x5ea1ac4605db72738488031e02f388c3382ed9203e667018f017286b114176ccf999c200c78830f6171ace4e25c010b64b0880b0c443b7b62f676ccf999c063b85ca1ac4505db24066708031e1ca3d84e2382969001a2110eda48bf9db240667018ee17286b114176c8f999c240c7823da80b0e2b25eb8f999c063c2c8c5190315baf584e708031e08b531c818ac97ac3e667018f045a98641056ebd31927380c78644ba938aff4e4598a264a2490159a0f26ece420dd7a633380c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b15Ok : Consistent target raw 7 v7b15 := chk7 (tab:=v7b15) (by decide +kernel)
def v7b16 := nd 11 0xd9b9a2b950d8b6fd9c8b2c46072c79800 12 0x2e50d22202cd9293e667018f017a86b11c172c93199c200c786dae5175271249cd2203040000000000040001829db8917f396498cce031dc2f50d62382dd92633384818f0cc1a1a711e150421007c824291ff2f688c8f999c063b85ca1a44506232404e708031e02e50d62202cd92640667088f017b04419c176e50139c200c786409c60aace2588514a80f1000000008000000048846fee5e0edb9f33380c770bce230ce0bb6e809ce10063c3f887504d38a722c5131385a2080bcc843fb122fa76e49ce10063bc3559c9c470ca200801010000000080000000508362fe5ecedb999c200c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b16Ok : Consistent target raw 7 v7b16 := chk7 (tab:=v7b16) (by decide +kernel)
def v7b17d := ne 0x2db7a70d1c532059c9c4f289249d4034902c681204f30000000100000000810edddcbd9db733380c76
def v7b17 := planBranch v7b17d v7b15 v7b16
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b17Ok : Consistent target raw 7 v7b17 := br7 (v:=v7b17d) (by decide +kernel) v7b15Ok v7b16Ok
def v7b18 := nd 11 0xa7d3663a40f754d15701ec30e48832800 12 0x2c8c5390315fbb404e708031e02f50d22382dd9a927384018f0179c4619416ecd31f33380c780bd43488e0b964a49ce10063c05e71106505cb24c80cce111e02f38883282e592640667018f0179c46194172c931f33380c78570d0d388e12a080201090000000020000000708122fe5ecdd92933380c770bd43488e0b764a49ce12063c05e71186505bb24c80cce031e21ac1c6169c49ec4421001f2210a45fcfda23727384018ee17a86b11c16ecd3199c200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b18Ok : Consistent target raw 7 v7b18 := chk7 (tab:=v7b18) (by decide +kernel)
def v7b19 := nd 11 0x15ca86ca8886f79bcb1455e62c93000 11 0x6da9c57faea59c5b8180092482c94407a60000000200000001821dba391b3b6e98cce031dc2e50d62202ed9293e667018f017286b114188f0f939c200c780b943588a0c476809ce10063c05ca1ac45060bb404e708031e02f388c3282e5ba927384018f0179c46194172dd31f33380c780b94358880bb64990199c223c3734e2f35393945e46a2064a2490000c0c080000000000000344237c323e76c9320333a3b85e71186505cb74c66708031e16fb945d1069392713494b2c8a04d10191800000001000000060e06e6c5a0e5ba633380c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b19Ok : Consistent target raw 7 v7b19 := chk7 (tab:=v7b19) (by decide +kernel)
def v7b20d := ne 0xb2314e40c580ed0139c200c78
def v7b20 := planBranch v7b20d v7b18 v7b19
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b20Ok : Consistent target raw 7 v7b20 := br7 (v:=v7b20d) (by decide +kernel) v7b18Ok v7b19Ok
def v7b21d := ne 0x2db550b81672712f1984b2510131a0e36e6c5acdd9a633380c77
def v7b21 := planBranch v7b21d v7b17 v7b20
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b21Ok : Consistent target raw 7 v7b21 := br7 (v:=v7b21d) (by decide +kernel) v7b17Ok v7b20Ok
def v7b22 := nd 11 0xa3f2ea2abf0716c996099425e32832800 12 0x325a779481bf6ea49ce10063c196d3bca30dfb74c7ccce031e02e50d62203059a63e667018f017286b110188c931f33380c7822d4c32082bf6e98c939c063c05ca1ac44060b24c80cce031e0cb69de5206fdba633384018f0c896e41a4e2bfd391a54ac49965124901c9801000000000000060c26ece420fdba633380c7732da779461bf6498f999c063c05ea1ac4605db7524e708031e0cb69de5186edba63e667018f064b4ee29037eed2939c200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b22Ok : Consistent target raw 7 v7b22 := chk7 (tab:=v7b22) (by decide +kernel)
def v7b23 := nd 11 0x14265243f7b4dd5882ab3d461462800 11 0x2f68d2230311ba927384018f0179c46194184dd31f33380c780bd43588e0b764a53199c063c05e711865061b94c4e708031e02f388c32830dba6324e7018f0172869110188c949f33380c780bd43588c0c172989ce10063c2df570c013892faca2aaa0464830f8bf968436e98cce031dc2f50d6230311ba627384018f0c81672716da4cc2000110222410ed5c4bda1374c667018eeba1542ce4e24c02ab88420139208762fe5ed05ba633380c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b23Ok : Consistent target raw 7 v7b23 := chk7 (tab:=v7b23) (by decide +kernel)
def v7b24d := ne 0x17a86b118182dd3139c240c78
def v7b24 := planBranch v7b24d v7b22 v7b23
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b24Ok : Consistent target raw 7 v7b24 := br7 (v:=v7b24d) (by decide +kernel) v7b22Ok v7b23Ok
def v7b25 := nd 11 0x8aefc9c6b28586978fc99425e32832800 12 0xb94358880c476c8f999c063c192d3b8a40dfbb6e4e708031e0cb69dc5186fddb23e667018f0179c46190172dd92633380c780bd43588e0b966c93199c063c05e71186705db96e4e708031e02f50d62302edcb327384018f065b4ef28c36ec97a633380c7832da771461bb64bcf999c063c05ea1ac4705bb25c98cce031e164628c818afdbac27384018f017286b110176c971f33380c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b25Ok : Consistent target raw 7 v7b25 := chk7 (tab:=v7b25) (by decide +kernel)
def v7b26 := nd 11 0x1205eab70616a98fc99425e32832800 11 0x8f6a12c38ec9320333c4018f0bc938af71e1841901927d60d76c33992640667888ee45b58e41076498f999e240c7832c6201cc5b24c809cf12223c19ed284e70dd9f324e788031e14b2717123a6588501a2390ffa48339da0273c4018ee64b4eb2943767c9cf12200c780bda3488a0c482dc9ce10063c05ca1a44406241647ccce031e0cb69de5186fdbb24c667018f017a86b114188edb939c200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b26Ok : Consistent target raw 7 v7b26 := chk7 (tab:=v7b26) (by decide +kernel)
def v7b27d := ne 0x17286b11018aed91f33380c78
def v7b27 := planBranch v7b27d v7b25 v7b26
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b27Ok : Consistent target raw 7 v7b27 := br7 (v:=v7b27d) (by decide +kernel) v7b25Ok v7b26Ok
def v7b28d := ne 0x64b4ef29038cdd4939c200c78
def v7b28 := planBranch v7b28d v7b24 v7b27
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b28Ok : Consistent target raw 7 v7b28 := br7 (v:=v7b28d) (by decide +kernel) v7b24Ok v7b27Ok
def v7b29d := ne 0x17b46b118176dd3199c200c78
def v7b29 := planBranch v7b29d v7b21 v7b28
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b29Ok : Consistent target raw 7 v7b29 := br7 (v:=v7b29d) (by decide +kernel) v7b21Ok v7b28Ok
def v7b30d := ne 0xb71daf290764c132033384478
def v7b30 := planBranch v7b30d v7b14 v7b29
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b30Ok : Consistent target raw 7 v7b30 := br7 (v:=v7b30d) (by decide +kernel) v7b14Ok v7b29Ok
def v7b31 := nd 11 0xdf78f2ebd7296cf15b02fb44059432800 12 0x23da84b0e2b25ca4f939e063c2f7570a253892424e892010930e922fe18cdd4939e200c7733c6509cc1b74c649cf10063c19e8284e60d9293e649cf031e1802ff5709c49c8cd44203c4c38dabf863374c66788031dd7bb244e23880268401e20000000040000000ed6245fc3199293e667818eeb2314641056e989cf12200c7823da84b0e3b252809cf10063c3694e2bdd44a722f134ca0902d10191b6b0233619cc94a0273c4477598a2938a8924a99b2101d26d7a4048339929404e7818eee197bb844e2da5391a455a8d963451041249040a66dad088d8673252809cf8ec658c40518b64a4f939e240c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b31Ok : Consistent target raw 7 v7b31 := chk7 (tab:=v7b31) (by decide +kernel)
def v7b32 := nd 11 0x9ed246163c76c4bf54c23339c32832800 12 0x2c8c5390315f3b3e4e788031e164629c8106e5926404e7888f064b4ef29036ec94939e200c785918a32062b766989cf10063c11ea63905159b2527c9cf031e164629c818ae5926273c4018f065b4ef29036ec93199e200c78325a771481c4647c9cf10063c39e3100e5259b24c809cf111e1c5b8a6a4d85389616510003660000000200000001421ffbf8633b6e4e788031dd64629c818aed99f273c4018f065b4ee290376c8f999e200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b32Ok : Consistent target raw 7 v7b32 := chk7 (tab:=v7b32) (by decide +kernel)
def v7b33d := ne 0xb2314e40c576c90139e200c78
def v7b33 := planBranch v7b33d v7b31 v7b32
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b33Ok : Consistent target raw 7 v7b33 := br7 (v:=v7b33d) (by decide +kernel) v7b31Ok v7b32Ok
def v7b34 := nd 11 0xd556c233374586978fc99425e32832800 12 0x57ec3d53bb24e258592d10194410007262000000000000001320c03c97b3b3e649d0111dd673b2780b1d39271355a4904058824db090204d3110f09c4bd9d9f324e847681ae955fac174cb1d389e49260242c4d853448000148c0008000000000002e43fa122f676809d0111d9c9a714e43acb2ca480f900000001000000005e07e41f5ececf93a030447758e9c54f8e08068400788e41c87e2f6767c9d012223b992d3bca30e232527c9cf031e0c969de520705ba6273c4018f064b4ef28c382c949f273c0c7832da779461c16498f999e063c25c76bca41e0b24c809cf111e0c969d6520711d9f273c4018f064b4eb290382ecf939e200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b34Ok : Consistent target raw 7 v7b34 := chk7 (tab:=v7b34) (by decide +kernel)
def v7b35 := nd 12 0x9cc8c57886f26084f03e92b220312e000 11 0x554ac5d838f6109c4d04d809722318289004330000000040000000eda205febd99293e66847674cb12054044e25859088001e30002000000000000ed624048fd9929404e8088eeb2e053e8582b19622713e44924cb01213688004530002000000000000ed7a4048fd9929404e847678ea74592001c2dbc403f1fb32527c9d0131ddc7a714e43cb2cc80b9000000000000000476dd801f7ecc949f27402477760e5138ac354c59128b8c0441017980010000000000006af4ec6c5e0c93203e668477587025d2c044e25843288001e30002000000000000fd66c048bd992640668088eeb01ca3cd58701d389a0024e286c484612440128c000800000000000355bf6122f66499019a11d938aa163c3a0410000709d79c07e2f66498f99a0263bbb04e2292201a20000000800000001eb5e0b817b324c7ccd0071dd57b0f4e2c315da9f4e47dcce32ac2d101798000020000000000548584fa5e8ed29f27404477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b35Ok : Consistent target raw 7 v7b35 := chk7 (tab:=v7b35) (by decide +kernel)
def v7b36d := ne 0x2a04e2c3d63a7253e6aa248401840008101f980010000000000005c84f46c5e0ed01f27404477
def v7b36 := planBranch v7b36d v7b34 v7b35
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b36Ok : Consistent target raw 7 v7b36 := br7 (v:=v7b36d) (by decide +kernel) v7b34Ok v7b35Ok
def v7b37d := ne 0xb2314640c572dd3139e200c78
def v7b37 := planBranch v7b37d v7b33 v7b36
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b37Ok : Consistent target raw 7 v7b37 := br7 (v:=v7b37d) (by decide +kernel) v7b33Ok v7b36Ok
def v7b38 := nd 12 0x9408db7c375e63b4f84933bd2b11fe0ff000 12 0x30e726b1d8a2712ca20d30024d10191acd7a49256ced61f274044770b94358880b25298f9927423c3dd4e2ac58438f2ed90634102080bcc0000000100000003f69814fa3664a531f33423b992d638a315da64a7c9d0111e1c7a71562c3d39314349476251a4080bcc0000000008000003f69804fa3676a4f93a0223bac171e9c5c9ab14e4c50f20b94913563400000204b30000000002000000edaf093e8d9da93e4e84760b943588a0bb4c7cc93a0223c27177aa9dc62722c32245164a202d315af09048d9da63e649d08eeab958a71582a74b985a251002330000040000000000adaa05f4fd19294a7c9d08eea9d38b8c1c304004804040b561ba97a324c94f99a11ddc7ac44e2a749352a100008480008000000000003b7a10363f064a501f27423bb08760ac53892abea6c20109000000002000000046d102f27ecc949f324e8477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b38Ok : Consistent target raw 7 v7b38 := chk7 (tab:=v7b38) (by decide +kernel)
def v7b39 := nd 11 0x1b7ee3d629faf89bea714184d067800 11 0xb94348880b25ca4f93a0223c3e8562b19f0a712edc4187184480bcc008000000000000336c81493b664b949f27423b85ca1ac440592e4c7cc93a11e02e50d62202c97263e668088f0a8d38bcd562ef8b16c46414480006460040000000000001ab4c0a095b325c98f99a11dc2e50d62202c97263e4e8088f09c5deab17189c8b19114ca202338000000000000000c5bf0d04ad992e4c7c9d08ee172869110164b149f27404478562ab938ac4726c50d4a8594510121a6dda69276cc96293e4e84770b94358880b25898f99a0223c2c94e2a9d603dd2c928c22880131aad7a68256cc96263e668477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b39Ok : Consistent target raw 7 v7b39 := chk7 (tab:=v7b39) (by decide +kernel)
def v7b40d := ne 0x64b58e288364a53253e4e8478
def v7b40 := planBranch v7b40d v7b38 v7b39
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b40Ok : Consistent target raw 7 v7b40 := br7 (v:=v7b40d) (by decide +kernel) v7b38Ok v7b39Ok
def v7b41 := nd 11 0xd15896e055b9ecfb1c3aa748451470000 12 0x163ba54e2382c8202004240004000000000001421fd0917b3b64809d0111dc2e50d62282ed91f27404888f0b3314e408364bd61f274044780b94358860b25cb131f27423c19ea6390515931527c9d0031e1e8aae4e2b158516041a0080109800000000004000076dd82df660c98a93e4e8477325ac71462b25e99293a0223c3d155cf8138b144e468bb126512480b0db6f436fa3064bd49f27423b996a639030d92f4c7cc93a11e1532974e2e309527810001f20000000000200000d5ad0d9c8c192f4c7ccd08ee17286b10c164b94a63e4e847861caed87a716289c8dd50a2da24901619e9684df460ed79f27404477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b41Ok : Consistent target raw 7 v7b41 := chk7 (tab:=v7b41) (by decide +kernel)
def v7b42 := nd 11 0x1f3378e8cacd1d1952c53c25f060000 11 0x17286b110166c931f33404478586f3553aa34e259a80009a6922032341cf5cd8bd99b24c7ccd08ee17b04619c176dcf93a0200c787649c54fb0f54e5b0040c92482c94407a6000000020000000142121bfd783b6e7c9d0111ddfc2a74e238310a2000f900000000800000005087f46c5ecedb93a0200c77726c31e9b8a7eea9d389e49381240ac900b89a240148c0000000400000002803c37faf676dc9d0111d82f388c3382ed9203e4e8088f0b2154aa74e49c4b30024921100d0203b3210f6cd8bd9db33e4e8088ee17286b114176c8f99a0200c78764a9d87a71249624b280f1188302ff5eced91f3340447754eb3963a71240bb209201110887ec6c5eced91f33400c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b42Ok : Consistent target raw 7 v7b42 := chk7 (tab:=v7b42) (by decide +kernel)
def v7b43d := ne 0x1deac759cf01389640049245c41041940900503110f0ddcbd9db23e668476
def v7b43 := planBranch v7b43d v7b41 v7b42
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b43Ok : Consistent target raw 7 v7b43 := br7 (v:=v7b43d) (by decide +kernel) v7b41Ok v7b42Ok
def v7b44d := ne 0x64b58e298564b13253f404478
def v7b44 := planBranch v7b44d v7b40 v7b43
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b44Ok : Consistent target raw 7 v7b44 := br7 (v:=v7b44d) (by decide +kernel) v7b40Ok v7b43Ok
def v7b45d := ne 0x410610d0dee2712c2c844000f1800000002000000076f1206c5ecc949f33400c77
def v7b45 := planBranch v7b45d v7b37 v7b44
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b45Ok : Consistent target raw 7 v7b45 := br7 (v:=v7b45d) (by decide +kernel) v7b37Ok v7b44Ok
def v7b46 := nd 11 0xd0d886b2d0089ee759c27837832832800 12 0x2ce7609c58f38d2c12502818088240706000020000000000183121bb978376498f99a11dc2f388c3282dd926404e8088f0aed5fa715404c28400101e2310f69d88d9e3b3e4e8088ee172869110166c949f27404478562a8d388e42aaa40078987691363f666c949f27423baee74a9c47854109001f2605f6c48bc9cb24c4e8088ee17a86b11c16ec9319a0200c7859ca9d5c271240bb20920111304302ff5ecdd926334044776dab3975271249c24b280f120c7ec6c5ecdd92633400c7771aae153b8e4e25900e2080492450650240140d023c3772f66ec9319a11d82f50d62382dd92627404888f0172869114188c8f93a0200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b46Ok : Consistent target raw 7 v7b46 := chk7 (tab:=v7b46) (by decide +kernel)
def v7b47 := nd 11 0x1c72fdd968d3011759db2ec44456000 11 0x17286b110176c931f3340447879a9c553b8c77a5c36e00d06810480e0c0800000000000003443c34723676c931f33423baccc5390315fbb3e4e808031e15db0e7889c54fa7234a958932ca249203930020000000000000b10d09be8c1fbb3e4e8088ee17a84619416ec949f27400c78614ec158a7153a58084926910000c0c0000400000000003866017fbf06ec949f27423babf590aed38a722c2a491468809cc0000000200000002f43d2492b67cecf93a0223b85e71106505cb24c809d0111e02f388c3282e59263e4e8088f017a86911c16ec9493a0200c7879eac5388e0b4c200c9304902ff7ecdd92927404477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b47Ok : Consistent target raw 7 v7b47 := chk7 (tab:=v7b47) (by decide +kernel)
def v7b48d := ne 0x179c4619416ec931f33400c78
def v7b48 := planBranch v7b48d v7b46 v7b47
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b48Ok : Consistent target raw 7 v7b48 := br7 (v:=v7b48d) (by decide +kernel) v7b46Ok v7b47Ok
def v7b49 := nd 11 0xd6b78ebf51996913da9aee3e062c32800 12 0x2e50d62203059263e668018f0c21673b05429c4bb4e06da6880a4d643817faf682c931f33423b85ca1ac44060b24c809d0111e02e50d62203059263e4e8098f064b58e28c57ec931f27404478325ac71462bb6e98f93a0223c3934e2e4553920c68a5407880000000400000003827c34fa3676dd313a0223b85ca1ac4405db2527c9d0111e1c9a71628ac49500070a81010000000001000000708f869f46ced9293e4e84770b943588a0c4767c9d010063c2bf562b21e22724e2692b24b1089a203230080000000000000b90e013e8da23b3e4e8088ee17286b114182ecf93a0200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b49Ok : Consistent target raw 7 v7b49 := chk7 (tab:=v7b49) (by decide +kernel)
def v7b50 := nd 11 0x1646964c78c4d016da0634232832800 11 0xc96b1c5106dd9294c7c9d08f017a86b11c16ec94a6274044780b94348880c464a4f93a0223c05ca1a44406232527c9d0031e154be8562ab185271350adb6e068801718040000000000000748d029f66d119293e4e84770bd43588c0c16e989d010063c32379eae953a712e0031b2c1440586c13c0bfd7b416e989d0111dc2e50d22203059293e4e8018f0c2158b0b760ab1389b6ac493440466d2340bfdfb4164a4f93a11dc2e50d62203059a63e4e8088f017286b110188c931f27404478
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b50Ok : Consistent target raw 7 v7b50 := chk7 (tab:=v7b50) (by decide +kernel)
def v7b51d := ne 0x2a1544f3538933c12a80c900000000080000007a8702e25ed099263e668477
def v7b51 := planBranch v7b51d v7b49 v7b50
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b51Ok : Consistent target raw 7 v7b51 := br7 (v:=v7b51d) (by decide +kernel) v7b49Ok v7b50Ok
def v7b52d := ne 0x30c552af953a712f1926325101319c8700ff5ed05d9f27404477
def v7b52 := planBranch v7b52d v7b48 v7b51
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b52Ok : Consistent target raw 7 v7b52 := br7 (v:=v7b52d) (by decide +kernel) v7b48Ok v7b51Ok
def v7b53 := nd 11 0x8aefc9c6b28586978fc99425e32832800 12 0xb94348880c482c8f93a0223c192d638a315fb764989d0111e02e50d6220311db23e4e8088f064b58e28c57eed91f274044780bce230c80b96ec9313a0223c05ea1ac4705cb364989d0111e0c96b1c518add92f4c4e8088f064b58e28c576c979f274044780b94358860c464a531f27423c05ca1ac43060b25298f93a11e02e50d6220311da63e4e8088f017286b110182ed31f27404478
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b53Ok : Consistent target raw 7 v7b53 := chk7 (tab:=v7b53) (by decide +kernel)
def v7b54 := nd 11 0x15927fc28786d797ca943424f032800 11 0x2864e4a2545123a81280c936bd246e1bcc949f273e401721948488a3b24c7cccf11200c296506a5149a864e46c97498d101199c17fc6e1bcecf939e2240175998a72062b764989d110063c2ccc539020d9b24c7c9d1111e166629c818aed91f27444018f067b50961c764a4f93a2200c78598a294ea71258ad901520000000000000002edfb40dc3599293e4e8818ee67b50961c76498f99a2200c7850ca15652714e45c26424b89a202e36d6f784c359926404e8888ee64b58e29076498f93a2244478
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b54Ok : Consistent target raw 7 v7b54 := chk7 (tab:=v7b54) (by decide +kernel)
def v7b55d := ne 0x15029653e9c49b133200c100000000000000015e87fc6e1acecf93a2200c77
def v7b55 := planBranch v7b55d v7b53 v7b54
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b55Ok : Consistent target raw 7 v7b55 := br7 (v:=v7b55d) (by decide +kernel) v7b53Ok v7b54Ok
def v7b56 := nd 11 0xdc373266467804e7560a5c3404ec6b000 12 0x6929c548a8f4e4ae0d42492410801692203f30000000000001000e05728d8b59ba6274278802e9c5bface6649c8b29118d1211016180000000000008006a378c6c5fcc931f33427817682a59392bc25b550334811100000000000008005c07946c5fcecf93a13c401733da84b0e3b24c7c9d198200c192d3bca405bb24c4e7cc10060c969dc5202ed91f273e608030c0d812f75069c4b128004a34122033361e65dfcb19ba6273e60802e47b50961c764990139f30401860a9c541a7226ff79f480f11c832dfe58cecf939f30401721948488e3b764989cf11200c10ca424451ddb23e4e7889006138a8f506a45391642892c94090169b02bfc6e1acdd3139e224017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b56Ok : Consistent target raw 7 v7b56 := chk7 (tab:=v7b56) (by decide +kernel)
def v7b57 := nd 11 0x1ae72a55d88ef89beb183d861c91000 11 0x12f6148d392c931f275288803064b4eb29017698f93a93c4018506a399ca7125d522901920000000040000000e4467dfcb19ba6275278802ea0d8227252ace5389b4984b288088c0000000100000002e019eff2ce767c9d49e200bade2401470dbb24c4e8cf100616e1200a286ed91f274678803097b0a469c96e98f93a33c401851ea0d472715229c8dc24d20d4a340901c18000000400000000702b9c6e1acdd313a33c40174bd85234e4b2527c9d19e200c2dec291a7259263e668cf100619e3416809c54b272365649663401017180000004000000005e079c6e1bcecf93a33c4017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b57Ok : Consistent target raw 7 v7b57 := chk7 (tab:=v7b57) (by decide +kernel)
def v7b58d := ne 0x479d8619856e98f93a13c4018
def v7b58 := planBranch v7b58d v7b56 v7b57
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b58Ok : Consistent target raw 7 v7b58 := br7 (v:=v7b58d) (by decide +kernel) v7b56Ok v7b57Ok
def v7b59d := ne 0x432909114764a4f939e224018
def v7b59 := planBranch v7b59d v7b55 v7b58
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b59Ok : Consistent target raw 7 v7b59 := br7 (v:=v7b59d) (by decide +kernel) v7b55Ok v7b58Ok
def v7b60d := ne 0x64b58b28c57eed31f27404478
def v7b60 := planBranch v7b60d v7b52 v7b59
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b60Ok : Consistent target raw 7 v7b60 := br7 (v:=v7b60d) (by decide +kernel) v7b52Ok v7b59Ok
def v7b61d := ne 0x1d92b161e9c4925b2480c12000000000000000548502ff7ed1191f27404477
def v7b61 := planBranch v7b61d v7b45 v7b60
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b61Ok : Consistent target raw 7 v7b61 := br7 (v:=v7b61d) (by decide +kernel) v7b45Ok v7b60Ok
def v7b62d := ne 0xe78c40398b6499019273c4478
def v7b62 := planBranch v7b62d v7b30 v7b61
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b62Ok : Consistent target raw 7 v7b62 := br7 (v:=v7b62d) (by decide +kernel) v7b30Ok v7b61Ok
def v7b63 := nd 12 0xa2c91e8b97ab69355c46c3152b01be065000 12 0x64b4ef28c182c931fab3c4018604df17c3794e25c0ca2000004a60002000000000001c23fdbf82137649aacf1005d64629c8106cd9263f56788030a4d4cb7e6f29c4b819440000094c0004000000000002843fbff04276c8fd59e200bb39652c0938a8f2f026102490000bcc0004000000000002075ff790c66e9aa939e200bb03502ca58137b4e269949d485680118491004a30001000000000000e1d7edfc109ba6ab3c4016512be1388e0a24a000e9000080000000000076b122fe084c949fab3c40176ecbe1852894e4bed4ca7144921e249acb2010c81a200a860002000000000001daf48bf82132527eacf02c678ca139816498f99ab3c40186d2a65388e0802c8803e40002000000000001dadfd09021324c82acf1005d4cb736e49c9b4a71502be11b4dfadbc2b69a4da8c2440ac60002000000000001dad3ded821324c82acf10c47b50961c76498fd59e244018
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b63Ok : Consistent target raw 7 v7b63 := chk7 (tab:=v7b63) (by decide +kernel)
def v7b64 := nd 12 0x8357d071e6605fb5964ea41033021c0cd000 12 0xcf19427302c931fae66788030678ca139816498fd7273c40185f09c57e8ecc9352a03e4facc9bd921324c7ebcf1005d39271532a68934b568c810136f7b4660a4c931fab4440174b94358883c16498fd5a0200c25e7290651dbb24c7ead010061d52a74e23c4842a0324033fd185b937649aad01005dcea7258ea9d38960428825368101898087f4616e4ed91fab40401776ae7d53a714e4eccdb09d204651016186d7a69376cc96263f5680874e2ec1392a77405c84c0ca0110159800000200000000046d302f37ecc931f33568087750b01ceba64e2e95d21e2892921926a644a2918440ae600040000000000011adfd081b9324c82ad010c9c5d029b73a9c8b0c88b281012186f390f16e4c931fab404887
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b64Ok : Consistent target raw 7 v7b64 := chk7 (tab:=v7b64) (by decide +kernel)
def v7b65d := ne 0x758a9dd1a7273a9c4d05ca010d88c8251049204f3090fe8c29c9d9fab404016
def v7b65 := planBranch v7b65d v7b63 v7b64
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b65Ok : Consistent target raw 7 v7b65 := br7 (v:=v7b65d) (by decide +kernel) v7b63Ok v7b64Ok
def v7b66 := nd 11 0xcf36829dcd67e6c4d572493c832832800 12 0xc969de5182dd926cc4e788030ce538a7251cd20b001030100400181b6209efe1acdd366273c4017325a779460b25e9b2939e200c11e711866159264b949cf100617a2905ee9c539169c6910824822080e8db104b7f2d26e9b2939e200baf6508b3938a725e06dd6128c02880b0d51a07772fa649b29f333c0b99e3284e6059263f8cccf100616e1200a206c96263f72788030678ca13981649929fb93c401851ace538b2951e5b10a213288000626000000800000000100aefbd863374d709cf1005ccf19427302c931fb866788030472909110564b131fb73c4018
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b66Ok : Consistent target raw 7 v7b66 := chk7 (tab:=v7b66) (by decide +kernel)
def v7b67 := nd 11 0x14ce6740f754d154b23139859c5b000 11 0x2d05a29c561acf4e46dd4923130880b0d55bb6130de64990199d223b916d639041d9263e66709911e181a8e4e2d24900f0200408498144b7f2d2dcdd3139e200b85ca42444176324c7c9d1100602e5212220b076263e4e788030a3538a8f1c1000a00384c02efbfa7337d8989cf1005c2e5212220bb19263e667880301729091105d8c9320273c4018325a779460b7d498f939e200c2b84e2a3c7200444803c4c0ae5af92b37d4989cf1005d672716a49c89fd33280c12a370eae4fccb5263e667817
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b67Ok : Consistent target raw 7 v7b67 := chk7 (tab:=v7b67) (by decide +kernel)
def v7b68d := ne 0x52cc145980409e0794be4fcef51f273c4017
def v7b68 := planBranch v7b68d v7b66 v7b67
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b68Ok : Consistent target raw 7 v7b68 := br7 (v:=v7b68d) (by decide +kernel) v7b66Ok v7b67Ok
def v7b69d := ne 0x1729091105649929fb73c4018
def v7b69 := planBranch v7b69d v7b65 v7b68
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b69Ok : Consistent target raw 7 v7b69 := br7 (v:=v7b69d) (by decide +kernel) v7b65Ok v7b68Ok
def v7b70 := nd 11 0xbbb5e2543da6eac4155a463c25f032800 12 0xa8d60ac54e4b19621a99082d1202436dba48de3599293e4e8488ee60b58e29076498f99a0224478546a8961ac24e2589245a2110139aad7c46e1acc931f33424477582ad1642c74e4599112994404a6725f91bc6b3b3e4e808911dc8b6b1c820edd926333a4018f045b58e40c566c931f333a44785918a72083bb6e4e70890063c116d639041ddb23e66748031e08f6a12c392dd4939c224018f047b50961c96e98cce11200c785b09c5742ea4e45a24c2d92d1002e30000000000000002c1c6d8dc359ba6333a4018ee47b50961c764a4f999d200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b70Ok : Consistent target raw 7 v7b70 := chk7 (tab:=v7b70) (by decide +kernel)
def v7b71 := nd 11 0x11960039b66c978fc99425e32832800 11 0x3175b0ba15c2722e44892ca2025341e6dddcb19ba6333a6018eeb2314641056e989ce13300c7823da84b0e3b252809ce98063c016d639041d926406674c031e150b1759e9c98b3153584c60a240486eac1be9963324c80cce991dc8f6a12c392ed0139d304018f067a98e418764a4f93a3200c785998a72062b24c809d111223c2ccc539041dd9f2744448031e0c16b1c520edd92627404488f060b58e290776c8f93a0224478
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b71Ok : Consistent target raw 7 v7b71 := chk7 (tab:=v7b71) (by decide +kernel)
def v7b72d := ne 0x60b58e290764a4f93a0224478
def v7b72 := planBranch v7b72d v7b70 v7b71
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b72Ok : Consistent target raw 7 v7b72 := br7 (v:=v7b72d) (by decide +kernel) v7b70Ok v7b71Ok
def v7b73 := nd 11 0xc034825dc567e2b693aa1035651870800 12 0xb6b1c820ec931f33426018f09c550aa2584c21391ad8512532110169bad306ee58cc931f3342647733da84b0e3b24c809d098223c192d638a41d9263e4e809991e0cf6a12c392ecf93a1304018f0ad138ac861e9c8b44970b2ca2005c60000800000000001720c13fd633b3e4e84c111dcc969de520705ba6273a6018f064b4ef29036ec94939d300c7832da779481b76498cce98063c192d3b8a50ddb7273a608031e0cb69dc5206ed91f333a6018f0cb1762b86569c5391aa24b71a4d10169b0f922fe78cdd4939d300c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b73Ok : Consistent target raw 7 v7b73 := chk7 (tab:=v7b73) (by decide +kernel)
def v7b74 := nd 11 0x17a2c1c627fab693aa1035651870800 11 0x411586e513892ad2eb02010900010000000000006a3784245fcc93203342747733c6509cc1b74c649cf9c063c3204e2ae17fa722d098994d36892007060000000000000009808c3bb863374c667ce031dd6e1200a292c9320333e7018f0c5990271728bc9391a44d3122d22405e60000000000000009a8d03e9867324c80ccf9d1dd6e1200a30aed0139f384018f064b58e28c582c931f27426478325ac71483b764989d098223c192d638a41ddb23e4e84c111e0cf6a12c38ec949f27426018f0ab138aad58ac21391a4a512632110169b6d102ff78cc949f27426477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b74Ok : Consistent target raw 7 v7b74 := chk7 (tab:=v7b74) (by decide +kernel)
def v7b75d := ne 0x678d0139856498f9927426478
def v7b75 := planBranch v7b75d v7b73 v7b74
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b75Ok : Consistent target raw 7 v7b75 := br7 (v:=v7b75d) (by decide +kernel) v7b73Ok v7b74Ok
def v7b76d := ne 0x678ca139836e98c939d300c78
def v7b76 := planBranch v7b76d v7b72 v7b75
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b76Ok : Consistent target raw 7 v7b76 := br7 (v:=v7b76d) (by decide +kernel) v7b72Ok v7b75Ok
def v7b77d := ne 0x47b50961c764990199c224478
def v7b77 := planBranch v7b77d v7b69 v7b76
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b77Ok : Consistent target raw 7 v7b77 := br7 (v:=v7b77d) (by decide +kernel) v7b69Ok v7b76Ok
def v7b78 := nd 11 0xe6d872dbd529daeedab2f15185a482000 12 0x39e8101462d9293e4e84f031e1c7a71616a7539165230965024801898000000000000800761d02ff18cc949f27427c7733c6809cc2b24c7cc93a13e3c2dc240145259263e668ce031e16e1200a292c931f33427818f09c5c6ace718c79391b6696c92632d12400f8c000000000000400350bc3770c66498f99a13e3badc2401450d926404e84f111e16e1200a30aecf93a3384018f0b709005185767c9d09e200c787269c54b2c84e4af0dd0a2803411202f30000000000001000b80f0bfe319d9f27427888ee179c4619816e98f99a1380c785beba96727126d3b05308013100001000000000006063846c5acdd319a1380c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b78Ok : Consistent target raw 7 v7b78 := chk7 (tab:=v7b78) (by decide +kernel)
def v7b79 := nd 11 0xbbf5ea273e9708978fc99425e32832800 12 0x5bd85034e4b24c7ccd1a0223c2dc240145259263e668d0031e1512a363c9c5c627234a524b3622d02407060000001000000001a95e11b86b324c7ccd1a11dd6e1200a286c932027468088f0b709005185767c9d1a0200c787269c554a9653e9c8d526a4542ca2006460000001000000001781e11bc6b3b3e4e8d0111dd6f6200a38add313a33c4018f0e7a040518b64a4f93a33c0c785b848028a1b24c809d19e223c2dc24014615d9f2746788031e16f6200a38add313a3384018f0b7b10051c56e989d09e200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b79Ok : Consistent target raw 7 v7b79 := chk7 (tab:=v7b79) (by decide +kernel)
def v7b80d := ne 0x1c92717229c95c16261860248901698000000000000800704b86ff18cdd313a13c4477
def v7b80 := planBranch v7b80d v7b78 v7b79
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b80Ok : Consistent target raw 7 v7b80 := br7 (v:=v7b80d) (by decide +kernel) v7b78Ok v7b79Ok
def v7b81 := nd 11 0xc7975eb950d7eec755c2533dc62492000 12 0x658c40518b64a4fd59c240c7873c6201cc5b24c80cd59c223c1963100e62d9264156709111e0cf69427386ecf99ab384018f105938c154e4b1cb130086124480b4c0000010000000002443fef10c6767ccd59c063bb9d4e2b1db4a722cb4da3082c220313390fea48109da0ab384018ee64b4eb2943767eace12200c785bc48028e1b764989d1a0223c2dc2401450ddb23e4e8d0111e12f6140d392c949f27468088f0e7a040518b64a4f93a3400c7871ee4d38b9b53a9c8d51a4c4c940101818000000400000000765d806f1acc949f27468477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b81Ok : Consistent target raw 7 v7b81 := chk7 (tab:=v7b81) (by decide +kernel)
def v7b82 := nd 11 0x15d287caa88ae35942053404ec6b000 11 0xb2314e40c576ccfd59c200c785918a72062bb6482ace10063c11ed425871592e527eace031e0cf19427306dd4d527384018f0ca538b2b4e44eeedd901a261d245fe509ba9ab384018ee678ca139836e98cd59c200c786409c594ae84e4b74dd094023411202f3000000400000000081d7fdc4319ba633567018ee678ca1398364a4f99ab380c785918a32082b74d5670910063c11ed425871d9294156708031e1393196309c5b49605144906810169b6b023b6284c94a0ab384477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b82Ok : Consistent target raw 7 v7b82 := chk7 (tab:=v7b82) (by decide +kernel)
def v7b83d := ne 0x3694e2e7544a722d44130902d10171b6bd2024284c94a0ab380c77
def v7b83 := planBranch v7b83d v7b81 v7b82
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b83Ok : Consistent target raw 7 v7b83 := br7 (v:=v7b83d) (by decide +kernel) v7b81Ok v7b82Ok
def v7b84d := ne 0xb7090051496498f9927468478
def v7b84 := planBranch v7b84d v7b80 v7b83
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b84Ok : Consistent target raw 7 v7b84 := br7 (v:=v7b84d) (by decide +kernel) v7b80Ok v7b83Ok
def v7b85 := nd 11 0x8aefc9c6b28586978fc99425e32832800 12 0x4b8ed79483c164990559c223c192d3aca40e23b3f56708031e0c969d6520705d9fab384018f0b2314640c572dd3559c200c785918a72062be767eace10063c2c8c539020dcb24c82ace111e0c969de5206dd929ab384018f0b2314640c56ecd3559c200c7823d4c720a2b364a4fd59c063c2c8c5390315cb24d56708031e0c969dc52071191fab384018f0e78c40394966c9320ab384478
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b85Ok : Consistent target raw 7 v7b85 := chk7 (tab:=v7b85) (by decide +kernel)
def v7b86 := nd 11 0x1a9f21596a62ffd862a730c32832800 11 0x163271726ac54ea7234a92542d24480bcc000000000040000236e81799c664a4fd527423b99ed425871d9293f56808031e14ea7173a3d088320324dbf481b4a132527ead0031dccf1942730ac931f33568088f09c5deaa763ce31391b3596c924c6c94400f8c000001000000000216bc3710c66498f99ab423bb9d5949c4704015220101000100000000000076b7f424084c9320ab404477325ac71483b24c7ead012223c3934e2b1d4fa722d096624d36892007060000000000200001121e13cc633b3f549d0111dd5029f4e2b1c9c2454ca03c4721fd1b4213b3f56808031dcc969de5187119293f567018f064b4ef290382dd3559c200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b86Ok : Consistent target raw 7 v7b86 := chk7 (tab:=v7b86) (by decide +kernel)
def v7b87d := ne 0x64b4ef28c382c949fab380c78
def v7b87 := planBranch v7b87d v7b85 v7b86
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b87Ok : Consistent target raw 7 v7b87 := br7 (v:=v7b87d) (by decide +kernel) v7b85Ok v7b86Ok
def v7b88 := nd 11 0xb6753a74bd06d6978fc99425e32832800 12 0x193b256489c53916619082d46880b8db58917ba4264a4fd79c063bb9e3100e62d926415ccce111e08f6a02c38ac9320ae667018f101d9041e5e49c8b1126025a408018180000000000020004ab06fa258cc9320ae66747723da84b0e3b24c82bce10063c272632c61792712c2a148b4404860000800000000001fac19ed921324c82bce111dc8b6b1c820ec931faf384818f067b4a139c3767eb939c200c785998a72062b24c7ead111200c2ccc5390315bb24d56808031e166629c8106cd9263f568088f0b3314e40c576c8fd5a0200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b88Ok : Consistent target raw 7 v7b88 := chk7 (tab:=v7b88) (by decide +kernel)
def v7b89 := nd 11 0x12ce273e9708c7d5d2553e032832800 11 0x33c6509ca1c26498fd79c063c196d3bca30e0b24c7ebce031e0cf19427286dd926ae667018f065b4ef29036ec93579c200c7833c6509ce1bb647eb999c063c196d3b8a40ddb23f5e708031e0cf19427306dd357324e7018f0678ca139836e9ab999c200c78640aa138b295fe9c8d5251a9185a200646000000000000800103cdbb8963374d5ccce031dccf19427306c949fae667018f0678ca139836e9ab939c200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b89Ok : Consistent target raw 7 v7b89 := chk7 (tab:=v7b89) (by decide +kernel)
def v7b90d := ne 0xc0194aff4e29c8b132d34d10121800020000000000070f366ff484dd3579c200c77
def v7b90 := planBranch v7b90d v7b88 v7b89
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b90Ok : Consistent target raw 7 v7b90 := br7 (v:=v7b90d) (by decide +kernel) v7b88Ok v7b89Ok
def v7b91d := ne 0x678ca1398564a4fd527404478
def v7b91 := planBranch v7b91d v7b87 v7b90
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b91Ok : Consistent target raw 7 v7b91 := br7 (v:=v7b91d) (by decide +kernel) v7b87Ok v7b90Ok
def v7b92d := ne 0xf4e00bb16c29c5391a49aa2688012980000000800000005087f6ff084edbd59c200c77
def v7b92 := planBranch v7b92d v7b84 v7b91
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b92Ok : Consistent target raw 7 v7b92 := br7 (v:=v7b92d) (by decide +kernel) v7b84Ok v7b91Ok
def v7b93d := ne 0x4e4a9db6b8e5709c4da018a3249041292009004f340870ddcb59ba633427476
def v7b93 := planBranch v7b93d v7b77 v7b92
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b93Ok : Consistent target raw 7 v7b93 := br7 (v:=v7b93d) (by decide +kernel) v7b77Ok v7b92Ok
def v7b94 := nd 11 0xc1d6a6a245d7f0c956025b3ec64432800 12 0x5e71186605ba64b6e708031e02e50d22202c94a53f6e7018f0179c4619816e98fdb33380c785b4b7d6ea714e4b38d0502202068a2033300575dccb59ba6b6667018ee179c4619c17694fdb9c200c785b2b1d38a7259c581a0c068a202a3100f5bccbd9d9fb6667018ee959ca419896498fd5a130401833c6809cc1b24c7eb9927423c19e3284e6159263f5ccd0111e0cf6a02c38ac931fae668018f0ef9512a14e2c79391a4e524954c68120383000000000000400095a60dc4b199263f5ccd08ee678ca139856498fd727404478
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b94Ok : Consistent target raw 7 v7b94 := chk7 (tab:=v7b94) (by decide +kernel)
def v7b95 := nd 11 0x8aefc9c6b28586978fc99425e32832800 12 0x33da509ce1bb3f709cf10063c19e3284e60dba6b64e788031e0cf41427306c949fb64e7818f0e78c40398b649905b273c447833da509ce1bb3f6c9cf10063c19e3284e60dba6b84e708031e0cf19427306c931fb8667018f0172869110164b949fb7380c780b94358880b25c98fdb9c063c05ea1ac4705bac4d6e708031e02e50d22202c96293f6e7018f017286b114176b0fdb9c200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b95Ok : Consistent target raw 7 v7b95 := chk7 (tab:=v7b95) (by decide +kernel)
def v7b96d := ne 0x17286b11417698fdb33380c78
def v7b96 := planBranch v7b96d v7b94 v7b95
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b96Ok : Consistent target raw 7 v7b96 := br7 (v:=v7b96d) (by decide +kernel) v7b94Ok v7b95Ok
def v7b97 := nd 11 0xc1f6aaa2ce08f7059a1a9536232832800 12 0x5b848028a1b24c7ead09e200c05ca1ac440592c4c7edd0111e02e50d62202c94a63f6c9d08f017286b11417698fdb274044780bce230cc0b24c94fdba0223c05e71186605ba63f6c9d0111e15b2b84e29c95396340301a2880a8c025c37bad66e9ad93a0223baaf5629c4756901501b20c3a05eefd99293f6c9d08eea9952aa74e29c8b1289494653290203b3042f0dccbd99263f6ccd08eeabd5fabc4e29c9539a0b100040d1440666101e17dd7b3b3f6c9d0111dccf19427306dd35c273c4018f067a0a1398364a4fdc273c0c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b97Ok : Consistent target raw 7 v7b97 := chk7 (tab:=v7b97) (by decide +kernel)
def v7b98 := nd 11 0x18b2e3cb58a0fadc327f43457032800 11 0x2a84e2c816e12b239480c9000200000000000040236ee65acdd36233380c770b943588a0b24c831199c063c2d15b49c938c206406a040c2201e300040000000000009460df4cbf99264188cce8ee65b4ef29016498fd79f3040185b848028a1b24c7ead1a0200c05ca1a445059293f749d0111e156aaf4e2aadc9960602088078c000020000000000232e903fbf664a4fdd27423b85ca1ac45059263f74cd0111e151271760ef49018008481010257846e5ecc931fba6684775529c5c9abb255872901920000080000000000880f48febd9d9fba4e8088eeb7090051436498fd5a33c4018
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b98Ok : Consistent target raw 7 v7b98 := chk7 (tab:=v7b98) (by decide +kernel)
def v7b99d := ne 0x678ca139856498fdc27404478
def v7b99 := planBranch v7b99d v7b97 v7b98
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b99Ok : Consistent target raw 7 v7b99 := br7 (v:=v7b99d) (by decide +kernel) v7b97Ok v7b98Ok
def v7b100d := ne 0xe78c40398b649905c273c4478
def v7b100 := planBranch v7b100d v7b96 v7b99
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b100Ok : Consistent target raw 7 v7b100 := br7 (v:=v7b100d) (by decide +kernel) v7b96Ok v7b99Ok
def v7b101 := nd 11 0xa5f32a32c00634ad5281eb30c4845e000 12 0x32da779461b25e9b2999c063c192d3aca40ddafca4e708031e0c969d65206fd36527384018f0179c46198164992e533380c786449c9902b85ce9c4d2ad20e0093440646abc01bb969374d94cce031dc2f38883302c936540667018f0179c4619c176972939c200c780bd8220ce0bbca809ce10063c19ed42587159263f5ead010060cf19407302c931faf5678803017286b11416498fe233400c785449c5e6b8d2418040280f10a1306e65ecc931fc4668477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b101Ok : Consistent target raw 7 v7b101 := chk7 (tab:=v7b101) (by decide +kernel)
def v7b102 := nd 11 0x132dfe397586978fc99425e32832800 11 0xbce230cc0b24d94f99a0063c2974e2b39552a62c944d14080131aad486ee5e4c93653e6684770bd8230ce0bbca7c9d010063c2af4e2af187a722d38c924b4480acce42427faf27794f93a0223ba5ec291a71d926d0809cf111e12f6148d38ec9367404e7888f0179c4619816e9b3939c200c780bce220cc0b24d9d0199c063c05e71186605926ce7ccce031e02f60883382ef3a027384018f0678ca039816498fdcab3c4018
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b102Ok : Consistent target raw 7 v7b102 := chk7 (tab:=v7b102) (by decide +kernel)
def v7b103d := ne 0x64b4eb29037eef2939c200c78
def v7b103 := planBranch v7b103d v7b101 v7b102
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b103Ok : Consistent target raw 7 v7b103 := br7 (v:=v7b103d) (by decide +kernel) v7b101Ok v7b102Ok
def v7b104 := nd 11 0xc914b66446366cb45362073444f46c000 12 0x179c461981649b39f33400c785429c5d839463c5d111b289040003230000000200000000f5a908d8bc9926ce7ccd08ee179c441981649b3a0274044780bd8230ce0bbce7c9d010063c2af5769c587a7253e695d8db4926824407260000000400000001721211b5793bce7c9d0111dd6e1200a286c931fb95680803064b58e28c564bd36527404478325ac71441b2529b29f27423c192d3aca315da6ca7c9d0111e02f388c3302c9325ca4e8088f017a846198164a729f27400c78616abd38ab0554c28d403446880121b6d402ff7e4c94e53e4e8477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b104Ok : Consistent target raw 7 v7b104 := chk7 (tab:=v7b104) (by decide +kernel)
def v7b105 := nd 11 0x129a20bdc6eec4956a483c65f88c800 11 0x1c71ac4405926ca82d93111e02f388c3382ef29fb64c4018f0b7090051436498fdeab4040180bce230ca0b7649b393a0223c05e71186705db2ce7c9d0111e12f6140d38ec97a6ce4e8088f097b0a069c564a53673e4e84784bd85034e3bb4d9cf93a0223c05e711866059264b9c9d0111e02f508c3302c94e73e4e8018f0ec1c7be64e2a74b1064b4502000181800000010000000076d4006d7e4c94e73e4e8477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b105Ok : Consistent target raw 7 v7b105 := chk7 (tab:=v7b105) (by decide +kernel)
def v7b106d := ne 0x179c461981649b39f324e8478
def v7b106 := planBranch v7b106d v7b104 v7b105
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b106Ok : Consistent target raw 7 v7b106 := br7 (v:=v7b106d) (by decide +kernel) v7b104Ok v7b105Ok
def v7b107d := ne 0x179c461981649b29f324e8478
def v7b107 := planBranch v7b107d v7b103 v7b106
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b107Ok : Consistent target raw 7 v7b107 := br7 (v:=v7b107d) (by decide +kernel) v7b103Ok v7b106Ok
def v7b108d := ne 0x17286b110164b931fc5380c78
def v7b108 := planBranch v7b108d v7b100 v7b107
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b108Ok : Consistent target raw 7 v7b108 := br7 (v:=v7b108d) (by decide +kernel) v7b100Ok v7b107Ok
def v7b109 := nd 11 0xb7728e1f3d9586978fc99425e32832800 12 0x16d2ea5b6b717fa7136c56195016880bcc0000000000800003091a3572566fa93199c063bb948329c938b175e46a6c24b440090c000000000080000359a235327e65a9320333a3b99e3280e605926ca7ee55100612f3948330ac93653f6ea880309c5582ac58ab19391b49849688088c0002000000000003b6c834ffc665a549f27423ba5e7290661d926ce7ead0100602f388c3302c93673f749888f0979ca41987649b29fab4040180bce220cc0b24d9d05b26223c05e71186605926ce7ed93111e02f388c3302dd365b64c4018f017a846198164a729fb64c0c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b109Ok : Consistent target raw 7 v7b109 := chk7 (tab:=v7b109) (by decide +kernel)
def v7b110 := nd 11 0x12561837d586978fc99425e32832800 11 0x29d56228700a16c3b057e9d996a527c9d08ee17286b110165a931f324e847859c9c58f0e28409000202542f0d5c9d996a4c7ccd08ee9c587ac84e44aa9aae40708f03c25fa7677a8f93a0223b992d3bca40dfb7d44e708031e0c969de5206dd7ea27384018f065b4ef28c364bf51f33380c780b94358880b25da8f999c063c05ea1ac4705bacd44e708031e02e50d62202c966a3e667018f065b4ef28c36fa931f33380c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b110Ok : Consistent target raw 7 v7b110 := chk7 (tab:=v7b110) (by decide +kernel)
def v7b111d := ne 0x17a86b11c16fa931927380c78
def v7b111 := planBranch v7b111d v7b109 v7b110
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b111Ok : Consistent target raw 7 v7b111 := br7 (v:=v7b111d) (by decide +kernel) v7b109Ok v7b110Ok
def v7b112 := nd 11 0x8aefc9c6b28586978fc99425e32832800 12 0x325a779461b7d49b29310063c01ea118650596a5394f93031e0cb69de5106cb526ca7cc818f0071c6b10c165a9365404c44784b94358882b2d498fdbaa200c05ea1ac4705bea4d6c988031e02e50d62202cb5293f6c9818f017286b110165a931fb6640c780b94358880b2d49905b26223c05ca1ac4505dea3f6c988031e02e50d62202c966a3e4e8088f064b58f28c56fa931f27404478
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b112Ok : Consistent target raw 7 v7b112 := chk7 (tab:=v7b112) (by decide +kernel)
def v7b113 := nd 11 0x1245ef379628abd251e525e32832800 11 0xcb69de5206df62633384018f09c5392ce8344a027202a4820dbbba7337d898cce031dccb69de5187b19293e667018f045b58e40c567b131f33380c780b8e378880ec64990199c223c116d63903176324c80cce031e0cb69dc5206ef61f33384018f0af138ace4e44f5e6840608443b6f74e677b0f999c063bac8c5390315dec404e708031e00f38883282cb526ce809888f09731af290565a93673e4c4478
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b113Ok : Consistent target raw 7 v7b113 := chk7 (tab:=v7b113) (by decide +kernel)
def v7b114d := ne 0x478ca0394165a931fb9544018
def v7b114 := planBranch v7b114d v7b112 v7b113
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b114Ok : Consistent target raw 7 v7b114 := br7 (v:=v7b114d) (by decide +kernel) v7b112Ok v7b113Ok
def v7b115d := ne 0xae138b084e44ccfdc80b9304b86bf4acdf52627404477
def v7b115 := planBranch v7b115d v7b111 v7b114
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b115Ok : Consistent target raw 7 v7b115 := br7 (v:=v7b115d) (by decide +kernel) v7b111Ok v7b114Ok
def v7b116 := nd 11 0xc496fe53c427bade1251e530032832800 12 0x64b58e28c5d8c949f274044780b94378880ec64a4f93a0063c2ac4e2a75552b14e46aa26ca488090c000000000004000394e817fce6d8c949f27423baccc539020d9ec4c7c9d0111e0cb6b1c518bb19263e668088f065b58e40c5d8c931f33400c78718a898f271580aa9391e3732ac6892005e600000000000200018a5e1bba736c6498f99a11dd66629c8107b1926404e8088f0b3314e40c577b0f93a0200c784e2a9d393c424104720304421e13fe733bd87c9d0111dccb69de5187076263e667018f064b4ef29036fb14939c200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b116Ok : Consistent target raw 7 v7b116 := chk7 (tab:=v7b116) (by decide +kernel)
def v7b117 := nd 11 0x1866da4bc8aefc9c6a8231632832800 11 0xc969de5207b9ba6273c4018f064b4ef29037fb93139c200c785beba16e271267bef200d10000000000000000e1f006ee5a5b9ba633380c775b84802881ed6498f93a2223c05ca1ac43076b25298f93a11e02e50d62202ef6a63e4e8088f0a8df02ad7609c4b8092ca2404460000400000000001c37409b5fb6d64a4f93a11dd51aa27609c49e065940648000080000000000306bc3362f6dac931f33423baa7726ec938932bcaaa2a0464421e19b57b3bda7c9d0111dcc96b1c518b076263e4e8088f0b3314e40c56fb1313a0200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b117Ok : Consistent target raw 7 v7b117 := chk7 (tab:=v7b117) (by decide +kernel)
def v7b118d := ne 0x16ea7154e9c89ebcd200c1304b86ff9ccdf62627404477
def v7b118 := planBranch v7b118d v7b116 v7b117
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b118Ok : Consistent target raw 7 v7b118 := br7 (v:=v7b118d) (by decide +kernel) v7b116Ok v7b117Ok
def v7b119 := nd 11 0x8aefc9c6b28586978fc99425e32832800 12 0x73c6501cc5b24c82bd59c223c19ed280e70dd9faf56708031e0cb69de5286dd3579d304018f065b4ef290364a4fd79d300c785b8ed794a4b24c82bce98223c2ded4014715ba6ab42708031e1cf4080a316c949fab427018f0b7150051436499055a13844785b848028c2bb3f5684e10063c2dc240145259263e6684e911e02f3948328fb19263f56808030079ca4194565a93653f544018
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b119Ok : Consistent target raw 7 v7b119 := chk7 (tab:=v7b119) (by decide +kernel)
def v7b120 := nd 10 0x3f2e3728b0e5e7e5944bcca19400 11 0x192d3bca40f7374d56708031e08f6a12c38acb5a93f567018f097b0a469c7649b3a0ab38447833c6501cc1b74d72ace10063c19e8280e60d9293f72ace031e1cf19407316c9320b9567088f067b4a039c3767ee559c200c7833c6501cc1b74d6eace10063c19e8280e60d9293f6eace031e0cf69407386ecfdbab384018f0678ca039836e9abd59c200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b120Ok : Consistent target raw 7 v7b120 := chk7 (tab:=v7b120) (by decide +kernel)
def v7b121d := ne 0x67a0a0398364a4fd7ab380c78
def v7b121 := planBranch v7b121d v7b119 v7b120
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b121Ok : Consistent target raw 7 v7b121 := br7 (v:=v7b121d) (by decide +kernel) v7b119Ok v7b120Ok
def v7b122d := ne 0x179c461901dedd92627404478
def v7b122 := planBranch v7b122d v7b118 v7b121
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b122Ok : Consistent target raw 7 v7b122 := br7 (v:=v7b122d) (by decide +kernel) v7b118Ok v7b121Ok
def v7b123d := ne 0xb2314e40c573b13139c200c78
def v7b123 := planBranch v7b123d v7b115 v7b122
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b123Ok : Consistent target raw 7 v7b123 := br7 (v:=v7b123d) (by decide +kernel) v7b115Ok v7b122Ok
def v7b124d := ne 0x179c461981649b29fb6640c78
def v7b124 := planBranch v7b124d v7b108 v7b123
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b124Ok : Consistent target raw 7 v7b124 := br7 (v:=v7b124d) (by decide +kernel) v7b108Ok v7b123Ok
def v7b125d := ne 0x67b50961c76498fd7a0200c78
def v7b125 := planBranch v7b125d v7b93 v7b124
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b125Ok : Consistent target raw 7 v7b125 := br7 (v:=v7b125d) (by decide +kernel) v7b93Ok v7b124Ok
def v7b126d := ne 0x14cb7e6d0a4d7da944e27f16ec6c06c3853088004a30001000000000000b90febfc109d9fab3c4016
def v7b126 := planBranch v7b126d v7b62 v7b125
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b126Ok : Consistent target raw 7 v7b126 := br7 (v:=v7b126d) (by decide +kernel) v7b62Ok v7b125Ok
def j8 := hybridNode acts v7b126 db30 7
theorem chk8 {tab : MapTree PlanNode} (h : tab.all j8=true) : Consistent target raw 8 tab := hybridLevel (T:=target) (raw:=raw) (k:=7) (db:=db30) (acts:=acts) (prev:=v7b126) (tab:=tab) v7b126Ok db30Ok h
theorem br8 {v l r} (h : j8 v=true) (hl : Consistent target raw 8 l) (hr : Consistent target raw 8 r) : Consistent target raw 8 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=7) (db:=db30) (acts:=acts) (prev:=v7b126) v7b126Ok db30Ok h hl hr
def v8b0 := nd 11 0x1acaba48366084460800 7 0xd059e27160a9c9431b618a195420222c06526d0000008000ee6f8def2791f3b4c7c9cf1005d5c3395229c947a715ee79072208a202030030c000000c40169103f9b630befe5a0dd31f273c40174e4bdd5c29151e9c4d90ec4030000c22480221b02bbefe5acdd3139e200b3394e29c97bb5250a6c85426244c5542d3490208160c400000000000000231995792fe6498f99273c4018554b39992f74e25820c6092ca2412082092490912d0207637c6615fcbf99263e6678802ea0941a8650a9c57ba723d122b484b948843281025180004000000000007633b0fc5fcc931f273c488030c15392964e24992ebc319402a2380f7bfcbf9d9f273c4016
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b0Ok : Consistent target raw 8 v8b0 := chk8 (tab:=v8b0) (by decide +kernel)
def v8b1 := nd 11 0x1ea33bd267b0a98a4800 7 0xafd982c75789c5391ab89c4908926db4cb2c8448168c4000000000000002641b0f92f6767cc939c200c78878b05b4a7158e9c8d12493514e93692492414417192824881f4ce43fa922fe76809ce10063baef660b1d5e2715b69c8fa572362581c510691004b30000800000000000b907e1f8bd9d9f2738488031e1a934160a9c543272351206195c71908808924814cc0800000000000003803df4f23e76c931f273c401851ac319caf7518d49389e4024924b8592f1ac80088c1051200e66c03efbf97f3764989cf1005d5aa71504cf17ba864e47b6836ab8551348a09125102b980000000001000007636bede460c97a63e4e788030ad5a93014e29c9431a40a254c4c0481280008138e000000000000000331bdf492be64b131f273c4018
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b1Ok : Consistent target raw 8 v8b1 := chk8 (tab:=v8b1) (by decide +kernel)
def v8b2d := ne 0xcf138a725eea18b20d964968c21128b440008164c0000000002000003b19914f23e64a531f273c4018
def v8b2 := planBranch v8b2d v8b0 v8b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b2Ok : Consistent target raw 8 v8b2 := br8 (v:=v8b2d) (by decide +kernel) v8b0Ok v8b1Ok
def v8b3 := nd 11 0x193ea5bfd61a7ac60800 7 0x51abb96eab85b69c5391f3b246eb3190e10c94409660001000000000001c38fc3f16b374c4e70910063c369512c55622714e46915a65b1124d1681240926dac48091ff3252809ce10063c417728b0d38a725ce69068272c0910e32d0001029990000000000000006ab46c6c5e0c93203e667018f0bc9ca3155869c4b4224812ca2110000201beb360245fcc932033384018f1045393165e4c55389a342a492498418512492126802081b8df5831db2fe64990199c223bbcd4e4e5203ac34e268009acb4d901984925924100928020763556ed848bf992640667018eee51392f24e2486c4f2396402a25568df4cbf992640667476
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b3Ok : Consistent target raw 8 v8b3 := chk8 (tab:=v8b3) (by decide +kernel)
def v8b4 := nd 11 0x2fc4a06b088879000 6 0x18bb2059caa138a725ce782950806882b1060251a20000000103b9aaf06eee5a0dd31f33380c775dcc5d6ea724e2a04d6db69b148e156baa58c2408174c0000000000004003b787a362d06e990139c200c7872ab75392b84e25c05824820825b6cb0c2200160c4000000000000002071b1792d66e98c939c200c785beb6d5c2e84e29c96e9e9908005a2b0200000000c61a011440ee603affb896b374c649ce031dd6face62eba95c27136824924124104921288920b680240200f86c38d8bf96b374c66708031dd672b85feba939271340040204aa0236802045341c6dddcb59ba633380c76
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b4Ok : Consistent target raw 8 v8b4 := chk8 (tab:=v8b4) (by decide +kernel)
def v8b5d := ne 0x272686f71a23175549c4f04113422492490e24358480132802400401800000002000000076b122fe5ecc949f33380c77
def v8b5 := planBranch v8b5d v8b3 v8b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b5Ok : Consistent target raw 8 v8b5 := br8 (v:=v8b5d) (by decide +kernel) v8b3Ok v8b4Ok
def v8b6d := ne 0x27262ea85552715fa698400100858ca642040130dd59b87e2f66498f999c240c78
def v8b6 := planBranch v8b6d v8b2 v8b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b6Ok : Consistent target raw 8 v8b6 := br8 (v:=v8b6d) (by decide +kernel) v8b2Ok v8b5Ok
def v8b7 := nd 11 0x192e83bd64fc84884800 7 0x606bb9392b84e2c08d5125248a2a081400061a040b460000000001000001c3ad8a790b3752989ce10063c317586aa97ea712c05421244b3184c1249440a860000000080000001facd8a791b325298f999c063c3305dc9c9812712f018a231a449452204130000000000200000fde5e9bc841fa63e4e708031e1982c14e4af138afb35b69b5dad592c6a19630d0205d30000000002000000fd66c13c8d9da93e4e708031e02e50d62302ed31f324e708031e5773176449c940a7135b6da2c52b82d563291027190f1f6fa5a8dd32527384018f0b6d6d2c04e2bf5391a9549b1124946c603448138c15ab7752f4649929f33380c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b7Ok : Consistent target raw 8 v8b7 := chk8 (tab:=v8b7) (by decide +kernel)
def v8b8 := nd 11 0x24b33358e5ec87800 6 0x2e50d62282c97263e66708031e5e6ada79c9c561afd4e47d1b6e57258da4904d04ca440ba60040000000000001aacdaa095b325c98f999c063c05ca1ac450592e4c7c9ce10063caee654b75393024e26ac38000c06db6992ca440a27000000000000000183afda494b3758989ce10063c05ca1ac450592c4c7ccce10063cadb592b6938ac05869c8fdb37598c924160b448124d55bff412b664b131f33380c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b8Ok : Consistent target raw 8 v8b8 := chk8 (tab:=v8b8) (by decide +kernel)
def v8b9d := ne 0x61ccbd63a725f69c4db1588104db69a698659488164d65bfa492b676b0f939c200c78
def v8b9 := planBranch v8b9d v8b7 v8b8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b9Ok : Consistent target raw 8 v8b9 := br8 (v:=v8b9d) (by decide +kernel) v8b7Ok v8b8Ok
def v8b10 := nd 11 0x126616bc157a5c836000 7 0x17286b118176c8f939c244018f264b4eb29037ebd31f27384018f2b2314e40c564bd32527384018f2c898baee4e4c09389ac506410325124a2910249b2faf6de420dd7a627384018f0b596d2c34e2bf5391a4a2314a9326341a249205030000000000200000d56cdd9c8c192f4c7ccce031e1873305829c97da7134a2032265a60925148812ccf4b7aef23076bcf939c200c785918a72062b2589929f9c200c79
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b10Ok : Consistent target raw 8 v8b10 := chk8 (tab:=v8b10) (by decide +kernel)
def v8b11 := nd 11 0x29bccb6de7b491000 6 0x5ea1ac4805bb24c4e70910063c85ca1ac45059b24c7ccce10063cad679a9c961ad759c9c4fb2c000807524b8e12c2040ac60000000000040001829db9b17b336498f999c063c3d3714d856da726189c4f964924806b6012f0059200d2c6c2240008330000000100000000a10fedfcbd9db727384018eecc1672711e1485941021003123106c7fcbd9db23e66708031e16dac782ab3938964004925124924c64005920344240903c988876fee5eced91f33380c77
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b11Ok : Consistent target raw 8 v8b11 := chk8 (tab:=v8b11) (by decide +kernel)
def v8b12d := ne 0x15f43a8269c5391625268944c89c2ca208128c843fa922fe76c90139c200c78
def v8b12 := planBranch v8b12d v8b10 v8b11
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b12Ok : Consistent target raw 8 v8b12 := br8 (v:=v8b12d) (by decide +kernel) v8b10Ok v8b11Ok
def v8b13d := ne 0x5918a32062b75898f939c200c79
def v8b13 := planBranch v8b13d v8b9 v8b12
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b13Ok : Consistent target raw 8 v8b13 := br8 (v:=v8b13d) (by decide +kernel) v8b9Ok v8b12Ok
def v8b14d := ne 0x220b17512ae138966024924920824852424829a00900803c9b0e922fe7acdd4939c200c77
def v8b14 := planBranch v8b14d v8b6 v8b13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b14Ok : Consistent target raw 8 v8b14 := br8 (v:=v8b14d) (by decide +kernel) v8b6Ok v8b13Ok
def v8b15 := nd 11 0x180a5cc4d6788206a000 7 0x5c107185a7124257ec4108100312611245fcfd9bb2524e708031e1902724e2b9d671609211004000245309124902c9800008000000000060846eee5e0dd9263e667018f0179c4619816ec932027384018f2a355d2e05b6c3138a723d75b69e2c9ad08c844812cd875fb362d66ecd3139c200c785c8b1d392715285c08086c2640002408110c0000000000000802c53faf623678ecf939c200c78874bba09a714e45994912896a331a208110c0000000000080003857fb122fa72c93139c200c7859cae1388e065990450400400e89841b17f2f66ec93199c200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b15Ok : Consistent target raw 8 v8b15 := chk8 (tab:=v8b15) (by decide +kernel)
def v8b16 := nd 11 0x27948666473c36000 6 0x2f388c3302e5ba63e4e708031e42e50d62282ed9263e66708031e5e6a724e2bf561ace361b74060004926160b452205930200000000000000d10edd1c8d9db24c7ccce031e19829461d115392934e27950d30c7156308024928a440ba60040000000000001621bd779183f767c9ce10063c2ee5bea36192dd4e29c8f96492adc64a25201c688048174c00000000800000038747b362d072dd3139c200c780bce230cc0b76698f939c200c79
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b16Ok : Consistent target raw 8 v8b16 := chk8 (tab:=v8b16) (by decide +kernel)
def v8b17d := ne 0xbce220cc0b964990139c200c79
def v8b17 := planBranch v8b17d v8b15 v8b16
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b17Ok : Consistent target raw 8 v8b17 := br8 (v:=v8b17d) (by decide +kernel) v8b15Ok v8b16Ok
def v8b18 := nd 11 0x13add8aa747636036000 7 0x5ca1ac45060b34c7c9ce10063caa159c9c938bcd2e232580c0002080041025180000000080000007a876ae25ed099263e667018f0b998ba72542b39389a618092493440c80802009e6b21d8bf97b416498f999c063c05ca1ac45060b24c809ce10063cb22606d71772726049c4f341a0164000659449251488174c00800000000000038657b6f2107edd3139c200c78325a779481bf6498f939c200c79325a779481bb6e98f939c200c79
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b18Ok : Consistent target raw 8 v8b18 := chk8 (tab:=v8b18) (by decide +kernel)
def v8b19 := nd 10 0xe6b2eb0a5647800 6 0x2e50d6228311da63e4e708031e42e50d6228305da63e4e708031e4c969d65206fdda63e4e708031e42f50d62402dd9294c4e708031e546ab84e49c5819600c3659008002080204830400000000000000e997c5fcb421b74c4e708031e17028d574b6d3930c4e27e003249d9e0682008c2200160d847b17f2f682dd3139c200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b19Ok : Consistent target raw 8 v8b19 := chk8 (tab:=v8b19) (by decide +kernel)
def v8b20d := ne 0x325a779481bf6e98f939c200c79
def v8b20 := planBranch v8b20d v8b18 v8b19
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b20Ok : Consistent target raw 8 v8b20 := br8 (v:=v8b20d) (by decide +kernel) v8b18Ok v8b19Ok
def v8b21d := ne 0x5dcb6d3930c6049c4d4551240402db6aa2d361688174c0000000400000003847fb4f23676dd3139c200c78
def v8b21 := planBranch v8b21d v8b17 v8b20
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b21Ok : Consistent target raw 8 v8b21 := br8 (v:=v8b21d) (by decide +kernel) v8b17Ok v8b20Ok
def v8b22 := nd 11 0x10296d26e28836036000 7 0x50ca1538b71275d54a99688503126d6ff848339926404e788031e1c42815ee9c5b4a7234a26d26ba4a291291694641249241440f86dad3fed867324c809cf111dc8f6a12c412c931f273c488031e5b429452c9c949a713432e920120d8c86c005924925104103b19c87fdfe18cecf939e200c77325a779481bf6ec93139c200c790bce230ca0b96ec93139c200c790bd4358900b966c93139c200c79
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b22Ok : Consistent target raw 8 v8b22 := chk8 (tab:=v8b22) (by decide +kernel)
def v8b23 := nd 11 0x258bac50469c36000 6 0xb2314e40c566c931f273c4018f2c154b2726a4a4d389a212a8000085164a200128c843ffff0c676c8f939e200c78606a0547ab86049c4d4caa48a88022049601449249041040ec6c3affbf863374c4e788031dd7ba894e49c4905197003d4c7206c4dac48bf86332527c9cf10063c35d5eec29452725129c4f24e60d8612016480d805144924944103e1b6bd22fe18cc949f273c0c7733c6509ce1b24c7cc939e200c79
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b23Ok : Consistent target raw 8 v8b23 := chk8 (tab:=v8b23) (by decide +kernel)
def v8b24d := ne 0x2fd5ee9c47091502194840b49f59b57f0c66498f999e200c78
def v8b24 := planBranch v8b24d v8b22 v8b23
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b24Ok : Consistent target raw 8 v8b24 := br8 (v:=v8b24d) (by decide +kernel) v8b22Ok v8b23Ok
def v8b25 := nd 11 0x175e8038651456836000 7 0x546b01e6ace584b0d389e003197ab24384124904164824a0081d8d57bf6362f66498f99a0063bace54ee318f2712e210da0c04490035355af0ddcbd99263e66847674b01160ba65809c4d8600649249ac82436028481602da2400010c60004000000000001dadfd0917b324c809d0111dd60aa35809c54d1709010080063299408004c36de721f8bd99263e4e809111e15faa7582c3d63a7134934121226220920824920b689000040f86721fd1b17b3b3e4e808031dd53b0f58ea7d392713618018880b1a48100413390f09febd9d9f27404476325a779481c16498f939e200c79
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b25Ok : Consistent target raw 8 v8b25 := chk8 (tab:=v8b25) (by decide +kernel)
def v8b26 := nd 11 0x2abca669e8bc78000 6 0x1f42c653ab11389624931404905124104921a4880081b8db7e90363f664a4f93a0063bab153a9c47a024081500949b6e817fbf664a4f93a11d960b084e2b013929a375b09d490763020518002040b860004000000000001dbd3d1b178324c80f93a0223c3b0610a9d38920a94a4e2914c20076420000000000000011b4c0bc97b324c7cc93a0223c2ce760b018f2a74e49c4f201209019a4920824a05504946d8481040182d786e25ecc931f324e847754eb39842c34e25a094409443288000100df79b0362f66498f99a0200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b26Ok : Consistent target raw 8 v8b26 := chk8 (tab:=v8b26) (by decide +kernel)
def v8b27d := ne 0x2aa542ec153ac26109c4f07304c6e97082082492c90512010381bed302ff5ecc931f33404477
def v8b27 := planBranch v8b27d v8b25 v8b26
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b27Ok : Consistent target raw 8 v8b27 := br8 (v:=v8b27d) (by decide +kernel) v8b25Ok v8b26Ok
def v8b28d := ne 0x17bab86a4c09389621288000065104a200128d847ff7f0c66ec93139e200c78
def v8b28 := planBranch v8b28d v8b24 v8b27
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b28Ok : Consistent target raw 8 v8b28 := br8 (v:=v8b28d) (by decide +kernel) v8b24Ok v8b27Ok
def v8b29d := ne 0x325a779481b764bd3139c200c79
def v8b29 := planBranch v8b29d v8b21 v8b28
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b29Ok : Consistent target raw 8 v8b29 := br8 (v:=v8b29d) (by decide +kernel) v8b21Ok v8b28Ok
def v8b30d := ne 0x640b6d5c2ff59c9c4d201a4120924924804446120344240903e1a0876eee5ecdd92633380c77
def v8b30 := planBranch v8b30d v8b14 v8b29
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b30Ok : Consistent target raw 8 v8b30 := br8 (v:=v8b30d) (by decide +kernel) v8b14Ok v8b29Ok
def v8b31 := nd 11 0x1d12f9ca46f090478800 7 0x2b552ec2138b144e46914aa50945969a689248140c0000000000800003b6b436fa3064bd31f2740447856aacdc9aa76289c4d2442a10513001010049440ac700000000000000019b5e9a495b325898f93a0223c38f4e2ac584272628690481291d620514680008150c0000000002000003b69814fa3664a531f2740447871e9c5c9ab14e4c50d04120a2252092254202340000000103c1b6df869f46cc94a63e4e8477582e4d38aa75529c98a1e099891d0c095c0240a4680000001007837daf093e8d9da63e4e8088eead557a71610a9d4d2723d225949548e369c2d10251800002000000000056d586fa5e8c93253e4e8088f0ac54eb085889c4b2284419441288000104db7890363f664a4f93a0200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b31Ok : Consistent target raw 8 v8b31 := chk8 (tab:=v8b31) (by decide +kernel)
def v8b32 := nd 11 0x28ebd461279c69800 6 0x179c4619816ec931f27404018f2ec138a9a610a9cb86d80040192596482d1488164c0000400000000003862437faf06ec931f274044785dca9d388f0a0810b2920018930cff46c5ecdd92627404018f0c315c39154e9c4b20124920924a2632002402da2122401e4d827c37faf66ec9313a0223ba9b582a8d53a724e26a28000924925440100c2040b26c39ed9b17b336498f93a0223c2c754e9c47059041982141000e48843fa362f676c8f93a0200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b32Ok : Consistent target raw 8 v8b32 := chk8 (tab:=v8b32) (by decide +kernel)
def v8b33d := ne 0x726c3163a9f54e9c4d20124924d20904804444806344244803e1908786ff5eced91f27404477
def v8b33 := planBranch v8b33d v8b31 v8b32
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b33Ok : Consistent target raw 8 v8b33 := br8 (v:=v8b33d) (by decide +kernel) v8b31Ok v8b32Ok
def v8b34 := nd 11 0x18da6f3ca5886cca3800 7 0x678a1541b3b4e2a19391e2924e1273a5974a0a3408205c30000000800000000ec6f38dc3799263e4e8cf1006138b0c50ca15392aa34765a82452498285023452205d30000000000001000ec6f28d8bf99263e4e84f10061402fb5ee9c541a7235126ab8db4936230db682205936d665dfcb199263e4e7cc1006138a85506a05432723536aa6db0925425828812cdb5bfe370de6498f939e22401850ca154d271261e01b9b6c805840000000000000005dbdef1b86b324c7c9d110063c05ca1ac45060b24c7c9d010063cab5760c2159aa74e2680d960926c0c32c1408130d0000000000000003a43817faf682c931f27404478
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b34Ok : Consistent target raw 8 v8b34 := chk8 (tab:=v8b34) (by decide +kernel)
def v8b35 := nd 11 0x32c50d762aa8bd000 6 0x23da84b104b24c7ccce11200c795aeb6138ac35ce9c8db2ea49189b4534d3088028180000000000000016ab76c6e1acc931f333a4018f0b057229458ea4d38a723ef24d926c4c30c869a01102b180000000000000015c97f46e1acecf939c224018f0c3143aaa4e2a15391aec55220924b3182d1204c36c6f2d7c9f996a4c7c9cf10061602a77409c9cea713410013092ec2402096c465124a209240f861bdfd185b9324c7ead01005dbcaf8502bed4ca71341061846a4d4a934024026038126c04400431800080000000000076b7f6fe084c931fab3c4017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b35Ok : Consistent target raw 8 v8b35 := chk8 (tab:=v8b35) (by decide +kernel)
def v8b36d := ne 0x5069c97bb394e25804824c25124b4ca448130c0000000100000003b199f7f2ce6498f93a93c4018
def v8b36 := planBranch v8b36d v8b34 v8b35
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b36Ok : Consistent target raw 8 v8b36 := br8 (v:=v8b36d) (by decide +kernel) v8b34Ok v8b35Ok
def v8b37d := ne 0xe4d38b1454e48a800381a68a5540f080800000000000003843c34fa3676c931f27404478
def v8b37 := planBranch v8b37d v8b33 v8b36
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b37Ok : Consistent target raw 8 v8b37 := br8 (v:=v8b37d) (by decide +kernel) v8b33Ok v8b36Ok
def v8b38 := nd 11 0x102dcfa8e4446d836000 7 0x2e4660af177a714e468a485c1042c9a14083440a260000800000000001720d97f9633b3e4e74c10063c2ccc539041d9263e4e88890063ca71546ad160a9b5809c8f9ecf63b56db45a81a204b36dafc8de3599263e4e808911e164629c820edd9262738448031e564629c820eed91f2738448031e5722ee5baa3538a7235931491c3448028d008813cc000000000000000b875fa370d66e989ce11200c7823da84b104b2527c9ce11200c79
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b38Ok : Consistent target raw 8 v8b38 := chk8 (tab:=v8b38) (by decide +kernel)
def v8b39 := nd 11 0x2483455b29b488800 6 0x33da84b104b24c7c9d098200c79566ad138b146109c8da6e944970b4596590880281800020000000000076d306ff58cc931f27426088f064b4ef29436ec93139d304018f264b4ee294376c8f939d304018f2c5d81ae4570c0938a723f9224b7532596e16820d102b1800020000000000070f366fe58cdd3139d304018f0a8538ad85ccc5d552723daae4d24ca569b6068812cdd59b7772c66498f999d300c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b39Ok : Consistent target raw 8 v8b39 := chk8 (tab:=v8b39) (by decide +kernel)
def v8b40d := ne 0x23da84b104b24c809ce98200c79
def v8b40 := planBranch v8b40d v8b38 v8b39
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b40Ok : Consistent target raw 8 v8b40 := br8 (v:=v8b40d) (by decide +kernel) v8b38Ok v8b39Ok
def v8b41 := nd 11 0x1bbaccc5161070036000 7 0x2f388c3382dd31f2742708031e56faee5baae138a723551b6a34d14908db4c828902d18000100000000000706b946c5acdd313a1384018f105d392c359c9c4b20129030940129340a04002c180001000000000006a37846c5ecc931f33427018f0e5963abc4e29c8bc0db45b4920c30da641448164c0000800000000002e03ca362f6767c9d09c200c7872a9c5812b84e45c49b29965924b2d9490408160c0000000000000013815cb7f0c66e989cf9c200c786409c5672fd5ce9c8db31b449ada2cc91c8d1240164c000000000000001351b87770c66498f999f380c785b848028c2b24c809cf9c200c79
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b41Ok : Consistent target raw 8 v8b41 := chk8 (tab:=v8b41) (by decide +kernel)
def v8b42 := nd 10 0xc4ea7510d81b000 6 0x806a517dac74e2a4d391ee92f14894756546922c924920a2081d8ce43faff842767eace10063badc240146159263e4e8d010063cb935349c551b976289c8f0c8d1269ca1a8c9244d0240174c0000002000000003b2bc2378d66498f93a34044785b848028c2b24c7c9d19e200c795b848028c2b24c7c9d19c200c795b848028c2b24c7c9d09e200c79
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b42Ok : Consistent target raw 8 v8b42 := chk8 (tab:=v8b42) (by decide +kernel)
def v8b43d := ne 0x4e2c318a29a4e4aa8d1d8aa9124aa62d1548d2448174c0000000000004003b0bc37f8c66498f93a13c4478
def v8b43 := planBranch v8b43d v8b41 v8b42
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b43Ok : Consistent target raw 8 v8b43 := br8 (v:=v8b43d) (by decide +kernel) v8b41Ok v8b42Ok
def v8b44d := ne 0x1cb27152ca4d5e272374a0ca80926432345040814cc0000000000000012e03caff0c6767c9cf9c200c78
def v8b44 := planBranch v8b44d v8b40 v8b43
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b44Ok : Consistent target raw 8 v8b44 := br8 (v:=v8b44d) (by decide +kernel) v8b40Ok v8b43Ok
def v8b45d := ne 0x2d7582b19622725129c4fc692da0112d34c2859488154c000000000000000bb5e92370d664a4f939d200c78
def v8b45 := planBranch v8b45d v8b37 v8b44
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b45Ok : Consistent target raw 8 v8b45 := br8 (v:=v8b45d) (by decide +kernel) v8b37Ok v8b44Ok
def v8b46 := nd 11 0x1832893e16ea8749f000 7 0x181b7b6529c58127235c2532ab2926d126245924924144103b1b0ebf6ff084dd3559c200c7764ec9538aeb4e459448b4d37124996ca204a36d6245fe5099293f56708031e1ffafb73a9c544a7234492ea24da6948b2508d220924920a207d36d7a45fe5099293f567018ee678ca139c36498f99ab384018f29c56dae75fa9c9601a2b1d522492ac1508b1268902e9800000200000000042b7fee218cc931f33567018f09c5ceb694e44df7fd5bbc591c903a26d6fe8481099264156708031e1ceb737f8c6138b694e47944e849b1949128169364124904905103f9b6b4f7b6084c9320ab384477
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b46Ok : Consistent target raw 8 v8b46 := chk8 (tab:=v8b46) (by decide +kernel)
def v8b47 := nd 10 0xeb6e29d97141400 6 0xe4d38aa7534c51391b31b64a2caad992391928802c9800000000008000046d786f318cc931faa4e8088f0a6938b9d1c5154849026503126defe8da1099263f56808031e0c969de5207059263f56708031e5d5329762c0938a72368d6d92493134126880251b08ff6ff084dd926ab384018f0b2314e40c566c931fab384018f2e7563bb15269c5391b46b6c924989a093440128c843fbff84276c8fd59c200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b47Ok : Consistent target raw 8 v8b47 := chk8 (tab:=v8b47) (by decide +kernel)
def v8b48d := ne 0x395652c0938a725ba694381a49048000c619688150c0000000000400002075fb790c66e9aa939c200c78
def v8b48 := planBranch v8b48d v8b46 v8b47
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b48Ok : Consistent target raw 8 v8b48 := br8 (v:=v8b48d) (by decide +kernel) v8b46Ok v8b47Ok
def v8b49 := nd 11 0x108ddbb4b47473836000 7 0x19e3284e70d9263f6c9cf10063c85ca1ac450592c4c7edce10063c85e711867059264a7edce10063cada5b2b0138a7259c69048016200240b21868a20563046f5dccbd99263f6ccce031e0cf19427386c931fae66708031e57eb2054307538ae74e479151e24958d6ca4e3090240170c0000000000010002559b7712c66498fd733380c7833c6509ce1b24c7eb939c200c79
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b49Ok : Consistent target raw 8 v8b49 := chk8 (tab:=v8b49) (by decide +kernel)
def v8b50 := nd 11 0x284bad6828a488800 6 0x1912ed4e4ae140a7134ac4034d24d04c348b2d102b1b6f096fe5a4dd36527384018f0b59553204e4b3973a713c9644055211864340125102b18000000000000000eab406ee5e4c93653e667018f0179c4419c1649b2a027384018f2a8538b2059c4aca2aca8d394819900020000000000004a336ee65ecc931fc4667018f0a8d38b9354e4b2a2aab0d394819900000400000000004657a47f5ecc931fba4e8088f0ad957aaa4e29c9539a4120058124004d061a288158c30bc37baf66498fdb27404478
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b50Ok : Consistent target raw 8 v8b50 := chk8 (tab:=v8b50) (by decide +kernel)
def v8b51d := ne 0x33c6509ce1b24c7ee139e200c79
def v8b51 := planBranch v8b51d v8b49 v8b50
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b51Ok : Consistent target raw 8 v8b51 := br8 (v:=v8b51d) (by decide +kernel) v8b49Ok v8b50Ok
def v8b52d := ne 0x32764abf538a722cc30a8648494d468810cc0001000000000003f59b37ba426498fd79c200c78
def v8b52 := planBranch v8b52d v8b48 v8b51
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b52Ok : Consistent target raw 8 v8b52 := br8 (v:=v8b52d) (by decide +kernel) v8b48Ok v8b51Ok
def v8b53 := nd 11 0x108ddba553d236036000 7 0x5e71186705926ca7ed9310063c85e71186705926ce7c9d010063cbb055ef2538b084e4a68fb7a4add8e46d349269a09102e1800000010000000076d4846d5e4c93673e4e8088f0179c4619c1649b29f27404018f2a5d862af4e2aa9842723d6cdd5c6596492cb44812cdb6a437faf2649b29f274044780bce220ce0b24d9d0139c200c79325a779481b25e9b2939c200c79
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b53Ok : Consistent target raw 8 v8b53 := chk8 (tab:=v8b53) (by decide +kernel)
def v8b54 := nd 11 0x24141661aa84a8000 6 0xc969de5186cb526ca7c988031e42e50d62282cb5263f6c988031e5862af5549c54d27235362a5125124d8d26890271b61786bf4eccb5263e4e8088f064b4ef29036fa931f27384018f2b6d8baee4e4ae1812713e4280920842a025968812cc0000000000800003895eb5f2566fa93139c200c785acb69392c359cbf5389e4901854037184c1688128c000000000080000359ba35727665a931f33380c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b54Ok : Consistent target raw 8 v8b54 := chk8 (tab:=v8b54) (by decide +kernel)
def v8b55d := ne 0xcc160a7261cbed389adb6d16b96c6a0b19688138cf83ea5f27677a8f939c200c78
def v8b55 := planBranch v8b55d v8b53 v8b54
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b55Ok : Consistent target raw 8 v8b55 := br8 (v:=v8b55d) (by decide +kernel) v8b53Ok v8b54Ok
def v8b56 := nd 11 0x137dc7b234526f4a8800 7 0x2ccc53903176324c7c9d010063ca9a554acd8a27154e9c8fb2d567226989a4522009460000000000020001ca5e1bfe736c6498f93a0223c192d3bca40e0ec4c7c9ce10063cadb618a3538a725dc69005520205598d101f9b08bf6fe9ccdf62627384018f0b2314e40c567b131f27384018f265b4ef2903d8c931f33384018f2bf5602aa5ce9c5672723d6726cb54931340a40812cc000000000004000314bb7774e6d8c931f33380c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b56Ok : Consistent target raw 8 v8b56 := chk8 (tab:=v8b56) (by decide +kernel)
def v8b57 := nd 10 0xbb681855a94f400 6 0x678ca039c36498fdcab384018f2678ca039c36498fdbab384018f2678ca039c36498fd7ab384018f265b4ef29436498fd79d304018f2b7090051856498fd5a1384018f2a356fa725709c4b86d96d96db0d9718440134c00000000000000078fc4b7f2d2dcdd3139c200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b57Ok : Consistent target raw 8 v8b57 := chk8 (tab:=v8b57) (by decide +kernel)
def v8b58d := ne 0x546a9dd8271278196655114540cc8000080000000000386bc336af6dac931f27404478
def v8b58 := planBranch v8b58d v8b56 v8b57
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b58Ok : Consistent target raw 8 v8b58 := br8 (v:=v8b58d) (by decide +kernel) v8b56Ok v8b57Ok
def v8b59d := ne 0x5918a72062ec64990139c200c79
def v8b59 := planBranch v8b59d v8b55 v8b58
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b59Ok : Consistent target raw 8 v8b59 := br8 (v:=v8b59d) (by decide +kernel) v8b55Ok v8b58Ok
def v8b60d := ne 0xbce230ce0b24c972939c200c79
def v8b60 := planBranch v8b60d v8b52 v8b59
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b60Ok : Consistent target raw 8 v8b60 := br8 (v:=v8b60d) (by decide +kernel) v8b52Ok v8b59Ok
def v8b61d := ne 0x23da84b104b24c7eace12200c79
def v8b61 := planBranch v8b61d v8b45 v8b60
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b61Ok : Consistent target raw 8 v8b61 := br8 (v:=v8b61d) (by decide +kernel) v8b45Ok v8b60Ok
def v8b62d := ne 0xec158b8f6109c4b04b60c6d10c82492082c90512010381b6d102ff7ecc949f27404477
def v8b62 := planBranch v8b62d v8b30 v8b61
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b62Ok : Consistent target raw 8 v8b62 := br8 (v:=v8b62d) (by decide +kernel) v8b30Ok v8b61Ok
def j9 := hybridNode acts v8b62 db30 8
theorem chk9 {tab : MapTree PlanNode} (h : tab.all j9=true) : Consistent target raw 9 tab := hybridLevel (T:=target) (raw:=raw) (k:=8) (db:=db30) (acts:=acts) (prev:=v8b62) (tab:=tab) v8b62Ok db30Ok h
theorem br9 {v l r} (h : j9 v=true) (hl : Consistent target raw 9 l) (hr : Consistent target raw 9 r) : Consistent target raw 9 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=8) (db:=db30) (acts:=acts) (prev:=v8b62) v8b62Ok db30Ok h hl hr
def v9b0 := nd 12 0xed9d51be0a709477be65e54a3d824f128000 12 0x16dab5654b01392fb4e27cf1180a9888208a4c06db4d34c3259488210e000000000000000335bfb492b664b131f27384018f2c5d60a725549c57d9b609a42a5a4984d14a082c6a18000c3408218c0000000002000003b59b14f23664a531f27384018f2b1d5e2724e2bed609a410a13b026d009989c80000061801840804004b2cb2882d8df5bfa4f2367698f939c200c78570b758ba724e2a04d20d84174829869a0c06990c88015214c00000020820402d4db787b7f2d06e98f939c200c785baae1812ee4e49c4d281011000009025502236810410001d4d875fb7f2d66e989ce10063badb62eb01552714e46a4d8533126624a84224a30db6996590890439880000000000000046b362f25ecc931f324e708031e5672c362eaa9389608230224924904105124921b4808c900809940120100b037d66c5fcbd99263e66708031e1672c35fab9d3927135155a00a24040b01003490040c06aaddbbb97b324c7ccce031dd8aac16d29c560272345125092493622a441d252b4830924920a2119192824882dcdb5bfa122fe64990139c200c78504b058bac05549c56da724592abe95c8d8cc468581c510691007130000800000000000ed67e1f8bd99263e4e70910063cb30578b1d49a724e26b2e126a0640c86c100349120820003999c87f5fe5ececf939c200c776a4bdd4327250a9c4d00800290a58d44824a40044ca44803a1b637befe5fcc931f273c4017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b0Ok : Consistent target raw 9 v9b0 := chk9 (tab:=v9b0) (by decide +kernel)
def v9b1 := nd 12 0xe80d0fb879ff8706e157b4642f316d000 11 0x1862d662eb05392aa5f69c51d723819d6024536842e35012cb440e460000000000400001dcdf5af93b32d498f939c200c79762e757da715029c8da68a28cac936b293691291a8b2527124416492490510416c6dadfdbfc21324c7eace10063c2c1554b01862714e46a944a568552a5d81c3144ad142b19051208630000200000000000ec6f28d8bd99263e4e84e10063ca814e2c317daaa4e46d0763291419562201849360864691410208630000000000000004ec6f2dfc3199263e4e7ce10063cab35c8c5d552fb4e29c8f44c3a292125c0a082190864d0140834410460000800000000001dacd9bf963324c7c9ce98200c795aeb9160ac05029c5391f094612c9d2489c24d1141042044d0088208c000000000000000bb5bfa370d66498f939c224018f2a9d60b085809c4b86006492632090d809120444164904124900b6890000416c6dbdfd1b17b324c7c9d010063c2a7610c514d2724e26b4016b02800088002c0d24080319b6d786ff5ecc931f274044775eed497da725029c4d860820c8cd8c9203601201a0b2407000516492494410416c6dadffbf863324c7c9cf10063c2c15b69c9862fb4e268039248a28982dc021b0bad5049261688210c0800000000000003843fb4f23676c931f27384018f2ae1812db4e4c31389a4064b259249249a400d8048043859200b0891b0890002c8d847fb7f2f66ec93139c200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b1Ok : Consistent target raw 9 v9b1 := chk9 (tab:=v9b1) (by decide +kernel)
def v9b2d := ne 0x2b55acc5d60a725f69c4f1020c8540c31450326349824928a440f460000000000400001dadbdb7918325e98f939c200c79
def v9b2 := planBranch v9b2d v9b0 v9b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b2Ok : Consistent target raw 9 v9b2 := br9 (v:=v9b2d) (by decide +kernel) v9b0Ok v9b1Ok
def j10 := hybridNode acts v9b2 db30 9
theorem chk10 {tab : MapTree PlanNode} (h : tab.all j10=true) : Consistent target raw 10 tab := hybridLevel (T:=target) (raw:=raw) (k:=9) (db:=db30) (acts:=acts) (prev:=v9b2) (tab:=tab) v9b2Ok db30Ok h
theorem br10 {v l r} (h : j10 v=true) (hl : Consistent target raw 10 l) (hr : Consistent target raw 10 r) : Consistent target raw 10 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=9) (db:=db30) (acts:=acts) (prev:=v9b2) v9b2Ok db30Ok h hl hr
def v10b0 := nd 1 0x0 1 0x5b6c318baaa582b017da814e49c5500100009401860111011172010066154110144010001322211010100003a51b5bfb7f2f66498f939c200c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v10b0Ok : Consistent target raw 10 v10b0 := chk10 (tab:=v10b0) (by decide +kernel)
def rootNode : PlanNode := ⟨[],ps 0x40901829,codes 11 0 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 11 := root_plan (T:=target) (raw:=raw) (k:=10) (db:=db30) (tab:=v10b0) (acts:=acts) v10b0Ok db30Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t4_4_13740

namespace MonoInduced81021Support.Eliminate

open PEqualNP.CircuitLowerBounds

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

end MonoInduced81021Support.Eliminate

namespace MonoInduced81021Support.RepReads

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity MonoInduced81021Support.Eliminate
open PEqualNP.Represents

theorem wiresFrom_snoc (gs : List Gate) (g : Gate) (x : List Bool) :
    wiresFrom (gs ++ [g]) x = wiresFrom gs x ++
      [g.op.eval (g.inputs.map fun i => (wiresFrom gs x).getD i false)] := by
  rw [wiresFrom_append]; rfl

theorem getD_snoc (V : List Bool) (e : Bool) (i : ℕ) :
    (V ++ [e]).getD i false = if i = V.length then e else V.getD i false := by
  split_ifs with h
  · subst h; simp
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact List.getD_append _ _ _ _ h
    · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem needed (n : ℕ) (gs : List Gate) (hg : ∀ g ∈ gs, g.inputs.length ≤ 2) :
    ∀ N : Finset ℕ, ∃ N' : Finset ℕ, N'.card ≤ N.card + gs.length ∧
      ∀ x y : List Bool, x.length = n → y.length = n →
        (∀ i ∈ N', x.getD i false = y.getD i false) →
        ∀ i ∈ N, (wiresFrom gs x).getD i false = (wiresFrom gs y).getD i false := by
  induction gs using List.reverseRecOn with
  | nil => intro N; exact ⟨N, by simp, fun x y _ _ h => h⟩
  | append_singleton gs g ih =>
    intro N
    have hgs : ∀ g ∈ gs, g.inputs.length ≤ 2 := fun g' h => hg g' (List.mem_append_left _ h)
    have hg2 : g.inputs.length ≤ 2 := hg g (by simp)
    by_cases hm : n + gs.length ∈ N
    · obtain ⟨N', hc, hN⟩ := ih hgs (N.erase (n + gs.length) ∪ g.inputs.toFinset)
      refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
      · have h1 := Finset.card_union_le (N.erase (n + gs.length)) g.inputs.toFinset
        have h2 := Finset.card_erase_of_mem hm
        have h3 := List.toFinset_card_le g.inputs
        have h4 : 0 < N.card := Finset.card_pos.2 ⟨_, hm⟩
        rw [List.length_append, List.length_singleton]
        omega
      · have H := hN x y hx hy h
        rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
          length_wiresFrom, hx, hy]
        split_ifs with hk
        · congr 1
          apply List.map_congr_left
          intro a ha
          exact H a (Finset.mem_union_right _ (List.mem_toFinset.2 ha))
        · exact H i (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hk, hi⟩))
    · obtain ⟨N', hc, hN⟩ := ih hgs N
      refine ⟨N', ?_, fun x y hx hy h i hi => ?_⟩
      · rw [List.length_append, List.length_singleton]; omega
      · rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom,
          length_wiresFrom, hx, hy]
        have hk : i ≠ n + gs.length := fun h => hm (h ▸ hi)
        rw [if_neg hk, if_neg hk]
        exact hN x y hx hy h i hi

theorem op_mono (g : Gate) (hop : g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (S T : ℕ → Bool) (h : ∀ i, S i = true → T i = true)
    (he : g.op.eval (g.inputs.map S) = true) : g.op.eval (g.inputs.map T) = true := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop <;> rw [hop] at he ⊢
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id] at he ⊢
    exact fun i hi => h i (he i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id] at he ⊢
    obtain ⟨i, hi, hv⟩ := he
    exact ⟨i, hi, h i hv⟩

theorem mono (gs : List Gate) (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp))
    (x y : List Bool) (hl : x.length = y.length)
    (h : ∀ i, x.getD i false = true → y.getD i false = true) :
    ∀ i, (wiresFrom gs x).getD i false = true → (wiresFrom gs y).getD i false = true := by
  induction gs using List.reverseRecOn with
  | nil => exact h
  | append_singleton gs g ih =>
    have H := ih fun g' h' => hg g' (List.mem_append_left _ h')
    intro i
    rw [wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc, length_wiresFrom, length_wiresFrom,
      hl]
    split_ifs with hk
    · exact op_mono g (hg g (by simp)) _ _ H
    · exact H i

def inp (N : ℕ) (P : Finset ℕ) : List Bool := List.ofFn fun i : Fin N => decide ((i : ℕ) ∈ P)

theorem inp_getD (N : ℕ) (P : Finset ℕ) (i : ℕ) :
    (inp N P).getD i false = decide (i < N ∧ i ∈ P) := by
  unfold inp
  by_cases h : i < N <;> simp [List.getD_eq_getElem?_getD, h]

theorem oneEach_eq {n m : ℕ} (u : Fin n) (v : Fin m) :
    oneEach u v = inp (n + m) {(u : ℕ), n + (v : ℕ)} := by
  have hu := u.2
  have hv := v.2
  apply List.ext_getElem
  · simp [oneEach, inp]
  · intro i h1 h2
    simp only [oneEach, inp, List.length_append, List.length_ofFn] at h1 h2 ⊢
    by_cases hi : i < n
    · rw [List.getElem_append_left (by simpa using hi)]
      simp only [List.getElem_ofFn, Fin.ext_iff, Finset.mem_insert, Finset.mem_singleton,
        decide_eq_decide]
      omega
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_ofFn, List.length_ofFn, Fin.ext_iff, Finset.mem_insert,
        Finset.mem_singleton, decide_eq_decide]
      omega

def forcedL {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun u => ∃ v, A u v = true ∧ ∃ u', A u' v = false

def forcedR {n m : ℕ} (A : Fin n → Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun v => ∃ u, A u v = true ∧ ∃ w, A u w = false

theorem reads_le {n m s : ℕ} (A : Fin n → Fin m → Bool) (h : RepSizeAtMost A s) :
    (forcedL A).card + (forcedR A).card ≤ s + 1 := by
  obtain ⟨C, hC, hs, hR⟩ := h
  obtain ⟨S, hcard, hS⟩ := needed (n + m) C.gates (fun g hg => (hC g hg).2) {C.output}
  have hop : ∀ g ∈ C.gates, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) :=
    fun g hg => (hC g hg).1
  have hev : ∀ P, C.eval (inp (n + m) P) =
      (wiresFrom C.gates (inp (n + m) P)).getD C.output false := fun P => rfl

  have hoff : ∀ P w, w ∉ S → C.eval (inp (n + m) P) = C.eval (inp (n + m) (P.erase w)) := by
    intro P w hw
    rw [hev, hev]
    refine hS _ _ (by simp [inp]) (by simp [inp]) (fun i hi => ?_) _ (Finset.mem_singleton_self _)
    rw [inp_getD, inp_getD, decide_eq_decide, Finset.mem_erase]
    have : i ≠ w := fun e => hw (e ▸ hi)
    tauto
  have hmono : ∀ P Q : Finset ℕ, P ⊆ Q → C.eval (inp (n + m) P) = true →
      C.eval (inp (n + m) Q) = true := by
    intro P Q hPQ
    rw [hev, hev]
    refine mono C.gates hop _ _ (by simp [inp]) (fun i => ?_) _
    rw [inp_getD, inp_getD, decide_eq_true_eq, decide_eq_true_eq]
    exact fun ⟨a, b⟩ => ⟨a, hPQ b⟩
  have hA : ∀ (u : Fin n) (v : Fin m), C.eval (inp (n + m) {(u : ℕ), n + (v : ℕ)}) = A u v := by
    intro u v
    rw [← oneEach_eq]; exact hR u v
  have hL : ∀ u ∈ forcedL A, (u : ℕ) ∈ S := by
    intro u hu
    obtain ⟨v, h1, u', h2⟩ := (Finset.mem_filter.1 hu).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} u hw
    rw [hA, h1] at e
    have := hmono _ {(u' : ℕ), n + (v : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hRr : ∀ v ∈ forcedR A, n + (v : ℕ) ∈ S := by
    intro v hv
    obtain ⟨u, h1, w, h2⟩ := (Finset.mem_filter.1 hv).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} (n + v) hw
    rw [hA, h1] at e
    have := hmono _ {(u : ℕ), n + (w : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hsub : (forcedL A).image (fun u : Fin n => (u : ℕ)) ∪
      (forcedR A).image (fun v : Fin m => n + (v : ℕ)) ⊆ S := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hi; exact hL u hu
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi; exact hRr v hv
  have hdis : Disjoint ((forcedL A).image (fun u : Fin n => (u : ℕ)))
      ((forcedR A).image (fun v : Fin m => n + (v : ℕ))) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h2
    have := u.2
    omega
  have hcc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
    Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))] at hcc
  rw [Finset.card_singleton] at hcard
  have : C.gates.length ≤ s := hs
  omega

end MonoInduced81021Support.RepReads

namespace MonoInduced81021Support.RepInduced

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity MonoInduced81021Support.Eliminate
open PEqualNP.Represents MonoInduced81021Support.RepReads

open scoped Classical

section kill
variable (N : ℕ) (Z : Finset ℕ) (gs : List Gate)

def gat (j : ℕ) : Gate := gs.getD j ⟨.and, []⟩

noncomputable def st : ℕ → List Gate × (ℕ → Option ℕ)
  | 0 => ([], fun w => if w < N ∧ w ∉ Z then some w else none)
  | j + 1 =>
    let p := st j
    let g := gat gs j
    if ∃ i ∈ g.inputs, p.2 i = none then
      (p.1, Function.update p.2 (N + j)
        (if g.op = GateOp.and then none else (g.inputs.filterMap p.2).head?))
    else (p.1 ++ [⟨g.op, g.inputs.map fun i => (p.2 i).getD 0⟩],
      Function.update p.2 (N + j) (some (N + p.1.length)))

def Dead (j : ℕ) : Prop := ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i = none

theorem st_dead {j : ℕ} (h : Dead N Z gs j) : st N Z gs (j + 1) =
    ((st N Z gs j).1, Function.update (st N Z gs j).2 (N + j)
      (if (gat gs j).op = GateOp.and then none
        else ((gat gs j).inputs.filterMap (st N Z gs j).2).head?)) := by
  rw [st]; exact if_pos h

theorem st_keep {j : ℕ} (h : ¬ Dead N Z gs j) : st N Z gs (j + 1) =
    ((st N Z gs j).1 ++ [⟨(gat gs j).op, (gat gs j).inputs.map fun i =>
      ((st N Z gs j).2 i).getD 0⟩],
      Function.update (st N Z gs j).2 (N + j) (some (N + (st N Z gs j).1.length))) := by
  rw [st]; exact if_neg h

theorem st_ne {j w : ℕ} (h : w ≠ N + j) : (st N Z gs (j + 1)).2 w = (st N Z gs j).2 w := by
  by_cases hd : Dead N Z gs j
  · rw [st_dead N Z gs hd]; exact Function.update_of_ne h _ _
  · rw [st_keep N Z gs hd]; exact Function.update_of_ne h _ _

theorem st_late (j : ℕ) : ∀ w, N + j ≤ w → (st N Z gs j).2 w = none := by
  induction j with
  | zero => intro w h; simp [st, show ¬ w < N by omega]
  | succ j ih => intro w h; rw [st_ne N Z gs (by omega)]; exact ih w (by omega)

theorem st_final {j k w : ℕ} (hjk : j ≤ k) (h : w < N + j) :
    (st N Z gs k).2 w = (st N Z gs j).2 w := by
  induction k, hjk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [st_ne N Z gs (by omega)]; exact ih

theorem st_off {j k w : ℕ} (hjk : j ≤ k) (h : (st N Z gs k).2 w = none) :
    (st N Z gs j).2 w = none := by
  by_cases hw : w < N + j
  · rw [← st_final N Z gs hjk hw]; exact h
  · exact st_late N Z gs j w (by omega)

theorem st_len (j : ℕ) : (st N Z gs j).1.length +
    ((Finset.range j).filter fun i => Dead N Z gs i).card = j := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases hd : Dead N Z gs j
    · rw [if_pos hd, Finset.card_insert_of_notMem (by simp), st_dead N Z gs hd]
      show (st N Z gs j).1.length + _ = _
      omega
    · rw [if_neg hd, st_keep N Z gs hd]
      simp only [List.length_append, List.length_singleton]
      omega

theorem st_lt (j : ℕ) : ∀ w a, (st N Z gs j).2 w = some a → a < N + (st N Z gs j).1.length := by
  induction j with
  | zero =>
    intro w a h
    simp only [st] at h
    split_ifs at h with hw
    · simp only [Option.some.injEq] at h
      simp [st]; omega
  | succ j ih =>
    intro w a h
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd] at h ⊢
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self] at h
        split_ifs at h
        have hm := List.mem_of_mem_head? (Option.mem_def.2 h)
        obtain ⟨i, _, hi⟩ := List.mem_filterMap.1 hm
        exact ih i a hi
      · simp only [Function.update_of_ne hw] at h
        exact ih w a h
    · rw [st_keep N Z gs hd] at h ⊢
      simp only [List.length_append, List.length_singleton]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, Option.some.injEq] at h
        omega
      · simp only [Function.update_of_ne hw] at h
        have := ih w a h
        omega

variable (hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2)

include hgs in
theorem gat_ok (j : ℕ) : ((gat gs j).op = GateOp.and ∨ (gat gs j).op = GateOp.or) ∧
    (gat gs j).inputs.length ≤ 2 := by
  by_cases h : j < gs.length
  · have := hgs (gat gs j) (by rw [gat, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h)
    simpa using this
  · rw [gat, List.getD_eq_default _ _ (by omega)]; simp

include hgs in
theorem st_ok (j : ℕ) : ∀ g ∈ (st N Z gs j).1,
    g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]; exact ih
    · rw [st_keep N Z gs hd]
      intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · exact ih g hg
      · rw [List.mem_singleton.1 hg]
        have := gat_ok gs hgs j
        simpa using this

theorem take_succ (j : ℕ) (hj : j < gs.length) : gs.take (j + 1) = gs.take j ++ [gat gs j] := by
  rw [List.take_succ_eq_append_getElem hj, gat, List.getD_eq_getElem _ _ hj]

include hgs in

theorem st_val (P : Finset ℕ) (j : ℕ) (hj : j ≤ gs.length) : ∀ w,
    ((st N Z gs j).2 w = none → (wiresFrom (gs.take j) (inp N (P \ Z))).getD w false = false) ∧
    ∀ a, (st N Z gs j).2 w = some a → (wiresFrom (st N Z gs j).1 (inp N P)).getD a false =
      (wiresFrom (gs.take j) (inp N (P \ Z))).getD w false := by
  induction j with
  | zero =>
    intro w
    simp only [st, List.take_zero, wiresFrom, List.foldl_nil, inp_getD, Finset.mem_sdiff]
    constructor
    · intro h
      split_ifs at h with hw
      simp only [decide_eq_false_iff_not]; tauto
    · intro a h
      split_ifs at h with hw
      simp only [Option.some.injEq] at h
      subst h
      rw [decide_eq_decide]; tauto
  | succ j ih =>
    have H := ih (by omega)
    have hl1 : (wiresFrom (gs.take j) (inp N (P \ Z))).length = N + j := by
      rw [length_wiresFrom, List.length_take]; simp [inp]; omega
    have hl2 : (wiresFrom (st N Z gs j).1 (inp N P)).length = N + (st N Z gs j).1.length := by
      rw [length_wiresFrom]; simp [inp]
    have hok := gat_ok gs hgs j
    rw [take_succ gs j (by omega), wiresFrom_snoc]
    set V := wiresFrom (gs.take j) (inp N (P \ Z)) with hV
    intro w
    rw [getD_snoc, hl1]
    by_cases hd : Dead N Z gs j
    · rw [st_dead N Z gs hd]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, if_true]
        obtain ⟨i, hi, hoff⟩ := hd
        have hi0 := (H i).1 hoff
        rcases hok.1 with hop | hop
        · simp only [hop, if_true]
          refine ⟨fun _ => ?_, fun a h => by simp at h⟩
          rw [← Bool.not_eq_true, GateOp.eval, List.all_eq_true]
          intro h
          have := h _ (List.mem_map.2 ⟨i, hi, rfl⟩)
          rw [hi0] at this; simp at this
        · simp only [hop, reduceCtorEq, if_false]

          have hlen := hok.2
          constructor
          · intro h
            rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff] at h
            rw [← Bool.not_eq_true, GateOp.eval, List.any_eq_true]
            rintro ⟨b, hb, hb1⟩
            obtain ⟨i', hi', rfl⟩ := List.mem_map.1 hb
            have := (H i').1 (h i' hi')
            rw [this] at hb1; simp at hb1
          · intro a h
            obtain ⟨i', hi', hia⟩ := List.mem_filterMap.1 (List.mem_of_mem_head? (Option.mem_def.2 h))
            rw [(H i').2 a hia, GateOp.eval]
            have hne : i ≠ i' := by rintro rfl; rw [hoff] at hia; simp at hia

            have hall : ∀ b ∈ (gat gs j).inputs, b = i ∨ b = i' := by
              intro b hb
              by_contra hn
              push Not at hn
              have h3 : ({i, i', b} : Finset ℕ) ⊆ (gat gs j).inputs.toFinset := by
                intro c hc
                simp only [Finset.mem_insert, Finset.mem_singleton] at hc
                rcases hc with rfl | rfl | rfl <;> simpa
              have := Finset.card_le_card h3
              rw [Finset.card_eq_three.2 ⟨i, i', b, hne, fun e => hn.1 e.symm, fun e => hn.2 e.symm,
                rfl⟩] at this
              have := List.toFinset_card_le (gat gs j).inputs
              omega
            apply Bool.eq_iff_iff.2
            rw [List.any_eq_true]
            constructor
            · intro hv; exact ⟨_, List.mem_map.2 ⟨i', hi', rfl⟩, hv⟩
            · rintro ⟨b, hb, hb1⟩
              obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
              rcases hall c hc with rfl | rfl
              · rw [hi0] at hb1; simp at hb1
              · exact hb1
      · simp only [Function.update_of_ne hw, if_neg hw]
        exact H w
    · rw [st_keep N Z gs hd]
      by_cases hw : w = N + j
      · subst hw
        simp only [Function.update_self, if_true]
        refine ⟨fun h => by simp at h, fun a h => ?_⟩
        simp only [Option.some.injEq] at h
        subst h
        rw [wiresFrom_snoc, getD_snoc, hl2, if_pos rfl]
        simp only [List.map_map]
        congr 1
        apply List.map_congr_left
        intro i hi
        obtain ⟨b, hb⟩ : ∃ b, (st N Z gs j).2 i = some b := by
          cases h : (st N Z gs j).2 i with
          | none => exact absurd ⟨i, hi, h⟩ hd
          | some b => exact ⟨b, rfl⟩
        simp only [Function.comp_apply, hb, Option.getD_some]
        exact (H i).2 b hb
      · simp only [Function.update_of_ne hw, if_neg hw]
        refine ⟨(H w).1, fun a h => ?_⟩
        have hlt := st_lt N Z gs j w a h
        rw [wiresFrom_snoc, getD_snoc, hl2, if_neg (by omega)]
        exact (H w).2 a h

def Live (o : ℕ) : ℕ → Prop :=
  Relation.ReflTransGen (fun g w => ∃ j < gs.length, g = N + j ∧ w ∈ (gat gs j).inputs) o

theorem live_dep (o : ℕ) (x y : List Bool) (hx : x.length = N) (hy : y.length = N)
    (h : ∀ i, Live N gs o i → x.getD i false = y.getD i false) (j : ℕ) (hj : j ≤ gs.length) :
    ∀ w, Live N gs o w →
      (wiresFrom (gs.take j) x).getD w false = (wiresFrom (gs.take j) y).getD w false := by
  induction j with
  | zero => intro w hw; simpa [wiresFrom] using h w hw
  | succ j ih =>
    intro w hw
    have H := ih (by omega)
    rw [take_succ gs j (by omega), wiresFrom_snoc, wiresFrom_snoc, getD_snoc, getD_snoc,
      length_wiresFrom, length_wiresFrom, hx, hy, List.length_take, Nat.min_eq_left (by omega)]
    split_ifs with hwj
    · congr 1
      apply List.map_congr_left
      intro a ha
      exact H a (hw.tail ⟨j, by omega, hwj, ha⟩)
    · exact H w hw

include hgs in

theorem kill_count (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
    (ho : (st N Z gs gs.length).2 o ≠ none) :
    Z0.card ≤ ((Finset.range gs.length).filter fun i => Dead N Z gs i).card := by
  set k := gs.length with hk
  let K := (Finset.range k).filter fun j => Dead N Z gs j ∧ Live N gs o (N + j)
  let Y := (Finset.range k).filter fun j => (st N Z gs k).2 (N + j) = none ∧ Live N gs o (N + j)
  let Q : Finset (Σ _ : ℕ, ℕ) := K.sigma fun j =>
    (gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none
  let W := Z0 ∪ Y.image fun j => N + j
  have hYK : Y ⊆ K := by
    intro j hj
    obtain ⟨hjk, hz, hl⟩ := Finset.mem_filter.1 hj
    refine Finset.mem_filter.2 ⟨hjk, ?_, hl⟩
    by_contra hd
    have hjk' := Finset.mem_range.1 hjk
    rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_keep N Z gs hd] at hz
    simp at hz
  have hW : W ⊆ Q.image fun q => q.2 := by
    intro w hw
    have hw2 : (st N Z gs k).2 w = none ∧ Live N gs o w := by
      rcases Finset.mem_union.1 hw with h | h
      · obtain ⟨h1, h2, h3⟩ := hZ0 w h
        refine ⟨?_, h3⟩
        rw [st_final N Z gs (Nat.zero_le k) (by omega)]
        simp [st, h2]
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h
        exact (Finset.mem_filter.1 hj).2
    have hne : w ≠ o := fun e => ho (e ▸ hw2.1)
    rcases Relation.ReflTransGen.cases_tail hw2.2 with e | ⟨g, hg, j, hj, rfl, hi⟩
    · exact absurd e hne
    · have hoff := st_off N Z gs (show j ≤ k by omega) hw2.1
      refine Finset.mem_image.2 ⟨⟨j, w⟩, Finset.mem_sigma.2 ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ⟨w, hi, hoff⟩, hg⟩
      · exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 hi, hoff⟩
  have hWc : W.card = Z0.card + Y.card := by
    have : Disjoint Z0 (Y.image fun j => N + j) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h2
      have := (hZ0 _ h1).1
      omega
    show (Z0 ∪ Y.image fun j => N + j).card = _
    rw [Finset.card_union_of_disjoint this,
      Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  have hQ : Q.card ≤ K.card + Y.card := by
    show (K.sigma _).card ≤ _
    rw [Finset.card_sigma]
    calc ∑ j ∈ K, ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card
        ≤ ∑ j ∈ K, (1 + if j ∈ Y then 1 else 0) := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨hjk, hd, hl⟩ := Finset.mem_filter.1 hj
          have hjk' := Finset.mem_range.1 hjk
          have hok := gat_ok gs hgs j
          have hc := List.toFinset_card_le (gat gs j).inputs
          have hf := Finset.card_filter_le (gat gs j).inputs.toFinset
            fun i => (st N Z gs j).2 i = none
          split_ifs with hY
          · omega
          ·
            have hsome : (st N Z gs k).2 (N + j) ≠ none := fun e =>
              hY (Finset.mem_filter.2 ⟨hjk, e, hl⟩)
            rw [st_final N Z gs (show j + 1 ≤ k by omega) (by omega), st_dead N Z gs hd] at hsome
            simp only [Function.update_self] at hsome
            obtain ⟨i, hi, hia⟩ : ∃ i ∈ (gat gs j).inputs, (st N Z gs j).2 i ≠ none := by
              by_contra hn
              push Not at hn
              apply hsome
              split_ifs
              · rfl
              · rw [List.head?_eq_none_iff, List.filterMap_eq_nil_iff]; exact hn
            have hlt : ((gat gs j).inputs.toFinset.filter fun i => (st N Z gs j).2 i = none).card <
                (gat gs j).inputs.toFinset.card :=
              Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, List.mem_toFinset.2 hi, hia⟩)
            omega
      _ = K.card + Y.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_ite_mem,
            Finset.inter_eq_right.2 hYK, Finset.sum_const, smul_eq_mul, mul_one]
  have h1 := Finset.card_le_card hW
  have h2 := Finset.card_image_le (s := Q) (f := fun q => q.2)
  have h3 : K.card ≤ ((Finset.range k).filter fun i => Dead N Z gs i).card :=
    Finset.card_le_card fun j hj => by
      obtain ⟨a, b, _⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_filter.2 ⟨a, b⟩
  omega

include hgs in

theorem kill (o : ℕ) (Z0 : Finset ℕ) (hZ0 : ∀ i ∈ Z0, i < N ∧ i ∈ Z ∧ Live N gs o i)
    (P0 : Finset ℕ) (hP0 : Circuit.eval ⟨gs, o⟩ (inp N (P0 \ Z)) = true) :
    ∃ D : Circuit, Monotone2 D ∧ D.size + Z0.card ≤ gs.length ∧
      ∀ P, D.eval (inp N P) = Circuit.eval ⟨gs, o⟩ (inp N (P \ Z)) := by
  have hv : ∀ P, _ := fun P => st_val N Z gs hgs P gs.length le_rfl o
  simp only [List.take_length] at hv
  have ho : (st N Z gs gs.length).2 o ≠ none := by
    intro e
    have := (hv P0).1 e
    rw [show Circuit.eval ⟨gs, o⟩ (inp N (P0 \ Z)) =
      (wiresFrom gs (inp N (P0 \ Z))).getD o false from rfl, this] at hP0
    exact Bool.noConfusion hP0
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 ho
  refine ⟨⟨(st N Z gs gs.length).1, a⟩, st_ok N Z gs hgs _, ?_, fun P => (hv P).2 a ha⟩
  have h1 := kill_count N Z gs hgs o Z0 hZ0 ho
  have h2 := st_len N Z gs gs.length
  show (st N Z gs gs.length).1.length + Z0.card ≤ gs.length
  omega

end kill

theorem induced : ∀ (n m s : ℕ) (A : Fin n → Fin m → Bool) (R : Finset (Fin n)) (K : Finset (Fin m)), (∀ u ∈ R, ∃ v ∈ K, A u v = false) → (∀ v ∈ K, ∃ u ∈ R, A u v = false) → (∃ u ∈ R, ∃ v ∈ K, A u v = true) → PEqualNP.Represents.RepSizeAtMost A s → ∃ s' : ℕ, PEqualNP.Represents.RepSizeAtMost (fun u v => A u v && decide (u ∈ R) && decide (v ∈ K)) s' ∧ s' + ((Finset.univ.filter (fun a : Fin n => ∃ b : Fin m, A a b = true ∧ ∃ a' : Fin n, A a' b = false)).card + (Finset.univ.filter (fun b : Fin m => ∃ a : Fin n, A a b = true ∧ ∃ b' : Fin m, A a b' = false)).card) ≤ s + ((R.filter (fun a => ∃ b ∈ K, A a b = true)).card + (K.filter (fun b => ∃ a ∈ R, A a b = true)).card) := by
  intro n m s A R K hR hK ⟨u0, hu0, v0, hv0, h0⟩ ⟨⟨gs, o⟩, hC, hs, hrep⟩
  let BL := R.filter fun a => ∃ b ∈ K, A a b = true
  let BR := K.filter fun b => ∃ a ∈ R, A a b = true
  let Z : Finset ℕ := (Finset.univ.filter fun a : Fin n => a ∉ BL).image (fun a : Fin n => (a : ℕ)) ∪
    (Finset.univ.filter fun b : Fin m => b ∉ BR).image (fun b : Fin m => n + (b : ℕ))
  have hgs : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2 := hC
  have hop : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) := fun g hg => (hC g hg).1
  have hZl : ∀ a : Fin n, (a : ℕ) ∈ Z ↔ a ∉ BL := by
    intro a
    simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨x, hx, e⟩ | ⟨x, _, e⟩)
      · rwa [← Fin.ext e]
      · have := a.2; omega
    · exact fun h => Or.inl ⟨a, h, rfl⟩
  have hZr : ∀ b : Fin m, n + (b : ℕ) ∈ Z ↔ b ∉ BR := by
    intro b
    simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨x, _, e⟩ | ⟨x, hx, e⟩)
      · have := x.2; omega
      · rwa [← Fin.ext (show (x : ℕ) = b by omega)]
    · exact fun h => Or.inr ⟨b, h, rfl⟩
  have hmono : ∀ P Q : Finset ℕ, P ⊆ Q → Circuit.eval ⟨gs, o⟩ (inp (n + m) P) = true →
      Circuit.eval ⟨gs, o⟩ (inp (n + m) Q) = true := by
    intro P Q hPQ
    refine mono gs hop _ _ (by simp [inp]) (fun i => ?_) _
    rw [inp_getD, inp_getD, decide_eq_true_eq, decide_eq_true_eq]
    exact fun ⟨a, b⟩ => ⟨a, hPQ b⟩
  have hA : ∀ (u : Fin n) (v : Fin m),
      Circuit.eval ⟨gs, o⟩ (inp (n + m) {(u : ℕ), n + (v : ℕ)}) = A u v := by
    intro u v; rw [← oneEach_eq]; exact hrep u v
  have hoff : ∀ P w, ¬ Live (n + m) gs o w →
      Circuit.eval ⟨gs, o⟩ (inp (n + m) P) = Circuit.eval ⟨gs, o⟩ (inp (n + m) (P.erase w)) := by
    intro P w hw
    have := live_dep (n + m) gs o (inp (n + m) P) (inp (n + m) (P.erase w)) (by simp [inp])
      (by simp [inp]) (fun i hi => by
        rw [inp_getD, inp_getD, decide_eq_decide, Finset.mem_erase]
        have : i ≠ w := fun e => hw (e ▸ hi)
        tauto) gs.length le_rfl o Relation.ReflTransGen.refl
    rw [List.take_length] at this
    exact this
  have hL : ∀ u ∈ forcedL A, Live (n + m) gs o (u : ℕ) := by
    intro u hu
    obtain ⟨v, h1, u', h2⟩ := (Finset.mem_filter.1 hu).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} u hw
    rw [hA, h1] at e
    have := hmono _ {(u' : ℕ), n + (v : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hRr : ∀ v ∈ forcedR A, Live (n + m) gs o (n + (v : ℕ)) := by
    intro v hv
    obtain ⟨u, h1, w, h2⟩ := (Finset.mem_filter.1 hv).2
    by_contra hw
    have e := hoff {(u : ℕ), n + (v : ℕ)} (n + v) hw
    rw [hA, h1] at e
    have := hmono _ {(u : ℕ), n + (w : ℕ)} (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) e.symm
    rw [hA, h2] at this
    exact Bool.noConfusion this
  have hBL : BL ⊆ forcedL A := by
    intro a ha
    obtain ⟨_, b, hb, hab⟩ := Finset.mem_filter.1 ha
    obtain ⟨a', _, ha'⟩ := hK b hb
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hab, a', ha'⟩
  have hBR : BR ⊆ forcedR A := by
    intro b hb
    obtain ⟨_, a, ha, hab⟩ := Finset.mem_filter.1 hb
    obtain ⟨b', _, hb'⟩ := hR a ha
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a, hab, b', hb'⟩
  let Z0 : Finset ℕ := (forcedL A \ BL).image (fun a : Fin n => (a : ℕ)) ∪
    (forcedR A \ BR).image (fun b : Fin m => n + (b : ℕ))
  have hZ0 : ∀ i ∈ Z0, i < n + m ∧ i ∈ Z ∧ Live (n + m) gs o i := by
    intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ha
      exact ⟨by have := a.2; omega, (hZl a).2 h2, hL a h1⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hb
      exact ⟨by have := b.2; omega, (hZr b).2 h2, hRr b h1⟩
  have hZ0c : Z0.card = (forcedL A \ BL).card + (forcedR A \ BR).card := by
    have hdis : Disjoint ((forcedL A \ BL).image (fun a : Fin n => (a : ℕ)))
        ((forcedR A \ BR).image (fun b : Fin m => n + (b : ℕ))) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨v, _, hv⟩ := Finset.mem_image.1 h2
      have := u.2
      omega
    show (_ ∪ _ : Finset ℕ).card = _
    rw [Finset.card_union_of_disjoint hdis,
      Finset.card_image_of_injective _ (fun a b h => Fin.ext h),
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using h))]

  have hval : ∀ (u : Fin n) (v : Fin m),
      Circuit.eval ⟨gs, o⟩ (inp (n + m) (({(u : ℕ), n + (v : ℕ)} : Finset ℕ) \ Z)) =
        (A u v && decide (u ∈ R) && decide (v ∈ K)) := by
    intro u v
    by_cases hu : u ∈ BL
    · by_cases hv : v ∈ BR
      · have hu' := (Finset.mem_filter.1 hu).1
        have hv' := (Finset.mem_filter.1 hv).1
        rw [show ({(u : ℕ), n + (v : ℕ)} : Finset ℕ) \ Z = {(u : ℕ), n + (v : ℕ)} from by
          rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
          intro i hi
          rcases Finset.mem_insert.1 hi with rfl | hi
          · rw [hZl]; exact fun h => h hu
          · rw [Finset.mem_singleton.1 hi, hZr]; exact fun h => h hv, hA]
        simp [hu', hv']
      ·
        have hu' := (Finset.mem_filter.1 hu).1
        obtain ⟨b, hb, hab⟩ := hR u hu'
        have e1 : (A u v && decide (u ∈ R) && decide (v ∈ K)) = false := by
          by_contra hne
          simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
          exact hv (Finset.mem_filter.2 ⟨hne.2, u, hne.1.2, hne.1.1⟩)
        rw [e1]
        by_contra hne
        rw [Bool.not_eq_false] at hne
        have := hmono _ {(u : ℕ), n + (b : ℕ)} (fun i hi => by
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
          rcases Finset.mem_insert.1 h1 with rfl | h1
          · simp
          · rw [Finset.mem_singleton.1 h1] at h2; exact absurd ((hZr v).2 hv) h2) hne
        rw [hA, hab] at this
        exact Bool.noConfusion this
    ·
      have e1 : (A u v && decide (u ∈ R) && decide (v ∈ K)) = false := by
        by_contra hne
        simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
        exact hu (Finset.mem_filter.2 ⟨hne.1.2, v, hne.2, hne.1.1⟩)
      rw [e1]
      by_contra hne
      rw [Bool.not_eq_false] at hne
      obtain ⟨b, hb, a, hab⟩ : ∃ b : Fin m, (n + (v : ℕ) ∉ Z → b = v) ∧ ∃ a : Fin n, A a b = false := by
        by_cases hv : v ∈ BR
        · obtain ⟨a, _, ha⟩ := hK v (Finset.mem_filter.1 hv).1
          exact ⟨v, fun _ => rfl, a, ha⟩
        · obtain ⟨a, _, ha⟩ := hK v0 hv0
          exact ⟨v0, fun h => absurd ((hZr v).2 hv) h, a, ha⟩
      have := hmono _ {(a : ℕ), n + (b : ℕ)} (fun i hi => by
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
        rcases Finset.mem_insert.1 h1 with rfl | h1
        · exact absurd ((hZl u).2 hu) h2
        · rw [Finset.mem_singleton.1 h1] at h2 ⊢
          rw [hb h2]; simp) hne
      rw [hA, hab] at this
      exact Bool.noConfusion this
  obtain ⟨D, hD1, hD2, hD3⟩ := kill (n + m) Z gs hgs o Z0 hZ0 {(u0 : ℕ), n + (v0 : ℕ)}
    (by rw [hval]; simp [h0, hu0, hv0])
  refine ⟨D.size, ⟨D, hD1, le_rfl, fun u v => ?_⟩, ?_⟩
  · rw [oneEach_eq, hD3, hval]
  · have c1 := Finset.card_sdiff_add_card_eq_card hBL
    have c2 := Finset.card_sdiff_add_card_eq_card hBR
    have hs' : gs.length ≤ s := hs
    have e1 : (Finset.univ.filter (fun a : Fin n => ∃ b : Fin m, A a b = true ∧
      ∃ a' : Fin n, A a' b = false)).card = (forcedL A).card := by unfold forcedL; congr
    have e2 : (Finset.univ.filter (fun b : Fin m => ∃ a : Fin n, A a b = true ∧
      ∃ b' : Fin m, A a b' = false)).card = (forcedR A).card := by unfold forcedR; congr
    have e3 : (R.filter (fun a => ∃ b ∈ K, A a b = true)).card = BL.card := by congr
    have e4 : (K.filter (fun b => ∃ a ∈ R, A a b = true)).card = BR.card := by congr
    rw [e1, e2]
    try rw [e3, e4]
    omega

end MonoInduced81021Support.RepInduced

namespace MonoInduced81103
open MonoFront64141 MonoSlice64141
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
def rows : Finset (Fin 6) := {0,1,2,3}
def cols : Finset (Fin 6) := {1,2,3,4}
def matrix (i j : Fin 6) : Bool := Nat.testBit 5456035411 (6*i.val+j.val)
def reduced (i j : Fin 6) : Bool := matrix i j && decide (i∈rows) && decide (j∈cols)
def points : List (Fin 6 × Fin 6) := [(0, 2), (0, 3), (0, 1), (0, 4), (1, 2), (1, 3), (1, 1), (1, 4), (2, 2), (2, 3), (2, 1), (2, 4), (3, 2), (3, 3), (3, 1), (3, 4), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2)]
def point (r : Row) : Fin 6 × Fin 6 := points.getD r.val (0,0)
def input : List W := [33488911, 240, 3840, 61440, 0, 0, 0, 17476, 33493265, 8738, 34952, 0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem evInput : ∀ r : Row, input.map (fun w => obs w r)=oneEach (point r).1 (point r).2 := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem evOutput : ∀ r : Row, obs t4_4_13740.target r=reduced (point r).1 (point r).2 := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem supplies : input.all (numAvail t4_4_13740.raw)=true := by decide +kernel
private theorem minorLower {D : Circuit} (mono : Monotone2 D) (rep : Represents reduced D) :
    11 ≤ D.size := by
  let roots := t4_4_13740.raw.map obs
  have carry : ∀ w ∈ input.map obs, MonoContract64141.Avail roots w := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact numAvail_sound (List.all_eq_true.mp supplies _ hv)
  have lg : ∀ g∈D.gates,legal g := by intro g hg;simpa [legal] using mono g hg
  obtain ⟨s,hs,ho⟩ := circuit_reach_aux (p:=0) (roots:=roots) rfl carry D.gates lg
  have last := rd_available ho D.output
  have eq : rd (D.gates.foldl wireStep (input.map obs)) D.output=obs t4_4_13740.target := by
    funext r
    rw [←eval_rd,eval_scan,List.map_map]
    change D.eval (input.map (fun w => obs w r))=_
    rw [evInput,evOutput]
    exact rep _ _
  change 11 ≤ D.gates.length
  exact t4_4_13740.lower _ s (by simpa [roots] using hs) (eq ▸ last)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem sourceForced :
    (Finset.univ.filter (fun a : Fin 6 => ∃ b : Fin 6, matrix a b = true ∧
      ∃ a' : Fin 6, matrix a' b = false)).card +
    (Finset.univ.filter (fun b : Fin 6 => ∃ a : Fin 6, matrix a b = true ∧
      ∃ b' : Fin 6, matrix a b' = false)).card = 12 := by decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem leftActive : (rows.filter (fun a => ∃ b ∈ cols, matrix a b = true)).card = 4 := by
  decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem rightActive : (cols.filter (fun b => ∃ a ∈ rows, matrix a b = true)).card = 4 := by
  decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem noFullRow : ∀ a ∈ rows, ∃ b ∈ cols, matrix a b = false := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem noFullCol : ∀ b ∈ cols, ∃ a ∈ rows, matrix a b = false := by decide +kernel
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
private theorem hit : ∃ a ∈ rows, ∃ b ∈ cols, matrix a b = true := by decide +kernel

theorem fullLower (h : RepSizeAtMost matrix 14) : False := by
  obtain ⟨t, ⟨D, mono, count, rep⟩, small⟩ :=
    MonoInduced81021Support.RepInduced.induced 6 6 14 matrix rows cols noFullRow noFullCol hit h
  rw [sourceForced, leftActive, rightActive] at small
  have lower := minorLower mono (show Represents reduced D from rep)
  omega

end MonoInduced81103
end PEqualNP.Outside.L_meta_81103_aux

open PEqualNP.Outside.L_meta_81103_aux
theorem PEqualNP.Outside.L_meta_81103 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 5456035411 (6 * i.val + j.val)) C) := by
  rintro ⟨C, mono, _, size, rep⟩
  exact MonoInduced81103.fullLower ⟨C, mono, size, rep⟩
