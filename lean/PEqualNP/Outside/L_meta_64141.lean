import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64141_aux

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
def packDrop (width v : Nat) : Nat := v >>> width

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
open MonoSlice64141 MonoAuto64141

def rowBits {α : Type} (rows : List α) (f : α → Bool) : Nat :=
  rows.foldr (fun r acc => (acc <<< 1) ||| (if f r then 1 else 0)) 0
theorem rowBits_at {α : Type} (rs : List α) (f : α → Bool) (i : Nat) :
    (rowBits rs f).testBit i = if h : i < rs.length then f rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [rowBits]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [rowBits,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one,decide_false,Bool.false_and,Bool.false_or,
        List.length_cons,Nat.zero_lt_succ,dite_true,List.getElem_cons_zero]
      cases f r <;> simp
    | succ i =>
      simp only [rowBits,List.foldr_cons,Nat.testBit_or,Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i),decide_true,Bool.true_and,Nat.add_sub_cancel,
        List.length_cons,Nat.succ_lt_succ_iff,List.getElem_cons_succ]
      have h : (if f r = true then 1 else 0).testBit (i+1)=false := by
        cases f r <;> simp [Nat.testBit_succ]
      rw [h,Bool.or_false]; exact ih i
abbrev Marked := W × Nat × Nat
def mark (ps : List (Row × Row)) (w : W) : Marked :=
  (w,rowBits ps (fun a => obs w a.1),rowBits ps (fun a => !obs w a.2))
def markedGate (o : Bool) (a b : Marked) : Marked :=
  (word o a.1 b.1, if o then a.2.1 ||| b.2.1 else a.2.1 &&& b.2.1,
      if o then a.2.2 &&& b.2.2 else a.2.2 ||| b.2.2)
theorem markedGate_eq (ps : List (Row × Row)) (o : Bool) (a b : W) :
    markedGate o (mark ps a) (mark ps b)=mark ps (word o a b) := by
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    cases o <;> by_cases h : i < ps.length <;>
    simp [markedGate,mark,Nat.testBit_and,Nat.testBit_or,rowBits_at,h,obs_word,meetW,Bool.not_and,Bool.not_or]

def hits (a : Marked) : Nat := a.2.1 &&& a.2.2
def hitUnion (ws : List Marked) : Nat := ws.foldr (fun a b => hits a ||| b) 0
theorem hitUnion_at (ps : List (Row × Row)) (ws : List W) (i : Nat) :
    (hitUnion (ws.map (mark ps))).testBit i = if h : i<ps.length then
      ws.any (fun w => obs w ps[i].1 && !obs w ps[i].2) else false := by
  induction ws with
  | nil => simp [hitUnion]
  | cons w ws ih =>
    simp only [List.map_cons,hitUnion,List.foldr_cons,Nat.testBit_or,hits,mark,Nat.testBit_and,rowBits_at,
      List.any_cons]
    change (_ || (hitUnion (ws.map (mark ps))).testBit i)=_
    rw [ih]
    split <;> simp
def essentialPairs (T : W) (ps : List (Row × Row)) :=
  rowBits ps (fun a => obs T a.1 && !obs T a.2)
theorem hitUnion_eq (T : W) (ps : List (Row × Row)) (ws : List W) :
    ((essentialPairs T ps &&& hitUnion (ws.map (mark ps))) == essentialPairs T ps) =
       !(failPair T ps ws) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,Bool.not_eq_true',failPair,List.any_eq_false]
  constructor
  · intro eq pair mem
    obtain ⟨i,bound,he⟩ := List.mem_iff_getElem.mp mem
    subst pair
    have bit:=congrArg (fun h : Nat => h.testBit i) eq
    simp only [Nat.testBit_and,essentialPairs,rowBits_at,hitUnion_at,bound,dite_true] at bit
    simp only [counter]
    generalize obs T ps[i].1=x at *
    generalize obs T ps[i].2=y at *
    generalize ws.any (fun w => obs w ps[i].1 && !obs w ps[i].2)=z at *
    cases x <;> cases y <;> cases z <;> simp_all
  · intro all
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_and,essentialPairs,rowBits_at,hitUnion_at]
    split
    next h =>
      have e:=all ps[i] (List.getElem_mem h)
      simp only [counter] at e
      generalize obs T ps[i].1=x at *
      generalize obs T ps[i].2=y at *
      generalize ws.any (fun w => obs w ps[i].1 && !obs w ps[i].2)=z at *
      cases x <;> cases y <;> cases z <;> simp_all
    · rfl
end MonoFront64141

namespace MonoFront64141
open MonoSlice64141 MonoAuto64141

theorem singles_map_cov {α β : Type} (f : α → β) (ws : List α) :
    singles (ws.map f) = (singles ws).map (fun (a,r) => (f a,r.map f)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,singles,ih,List.map_map]
    rfl
theorem pairs_map_cov {α β : Type} (f : α → β) (ws : List α) :
    pairs (ws.map f) = (pairs ws).map (fun (a,b,r) => (f a,f b,r.map f)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons,pairs,ih,singles_map_cov,List.map_map,List.map_append]
    rfl
def markedChoices (a b : Marked) (r : List Marked) := [r,a::r,b::r,a::b::r]
theorem markedChoices_eq (ps : List (Row × Row)) (a b : W) (r : List W) :
    markedChoices (mark ps a) (mark ps b) (r.map (mark ps)) =
    (keepChoices a b r).map (List.map (mark ps)) := by rfl
def covChildren (T : W) (raw : List W) (k : Nat) (ws : List W) (ps : List (Row × Row))
    (exceptions : Nat) : List (List W) :=
  let required := essentialPairs T ps
  (pairs (ws.map (mark ps))).flatMap fun (a,b,r) =>
    [false,true].flatMap fun op =>
      let z := markedGate op a b
      if quickGate T raw ws exceptions a.1 b.1 z.1 then
        ((markedChoices a b r).filter (fun l => decide (l.length ≤ k) &&
          ((required &&& (hits z ||| hitUnion l)) == required))).map
            (fun l => z.1 :: l.map Prod.fst)
      else []
theorem flat_cov_congr {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x=g x) : xs.flatMap f=xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons w ws ih => simp only [List.flatMap_cons]; rw [h w List.mem_cons_self,ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
theorem markFirst_cov (ps : List (Row × Row)) (w : W) : (mark ps w).1=w := rfl
theorem covChildren_eq (T raw k ws ps ex) : covChildren T raw k ws ps ex =
    (quickChildren T raw k ws ex).filter (fun s => !(failPair T ps s)) := by
  unfold covChildren quickChildren
  rw [pairs_map_cov]
  simp only [List.flatMap_map,List.filter_flatMap]
  apply flat_cov_congr
  intro ⟨a,b,r⟩ _
  simp only [Function.comp_apply,List.filter_flatMap]
  apply flat_cov_congr
  intro op _
  rw [markedGate_eq]
  simp only [markFirst_cov]
  by_cases good : quickGate T raw ws ex a b (word op a b)=true
  · simp only [good,ite_true]
    change (((markedChoices (mark ps a) (mark ps b) (r.map (mark ps))).filter _).map _)=_
    rw [markedChoices_eq]
    simp only [List.filter_map,List.map_map,List.filter_filter]
    simp only [Function.comp_apply,List.length_map,List.map_map]
    congr 1
    · funext l
      simp [Function.comp_def,List.map_map,mark]
    · congr 1
      funext l
      simp only [Function.comp_apply,List.length_map]
      have eq:=hitUnion_eq T ps (word op a b::l)
      change ((_ &&& (hits (mark ps (word op a b)) ||| hitUnion (l.map (mark ps)))) == _)=_ at eq
      rw [eq,Bool.and_comm]
  · simp [good]
def covRoutedTest {T raw} (acts : List (Action T raw)) (tab : MapTree PlanNode) (db : MapTree Annotated)
    (k : Nat) (node : PlanNode) (exceptions base hints : Nat) :=
  let rest := covChildren T raw k node.ws node.pairs exceptions
  decide node.ws.Nodup && !(node.ws.contains T) && replay (reason acts tab db k) node.pools base rest hints
theorem covRoutedDead {T raw k} {acts : List (Action T raw)} {tab db node e b h}
    (ct : Consistent T raw k tab) (pd : poolDBValid T db)
    (ok : covRoutedTest acts tab db k node e b h=true) : Dead T raw (k+1) node.ws := by
  apply fastRoutedDead ct pd (e:=e) (b:=b) (h:=h)
  simpa only [covRoutedTest,covChildren_eq,fastRoutedTest] using ok
end MonoFront64141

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
  | e :: b :: h :: reasons => covRoutedTest acts prev db k {node with pools:=reasons} e b h
  | _ => false
theorem hybridNodeDead {T raw k} {acts : List (Action T raw)} {prev db node}
    (ct : Consistent T raw k prev) (pd : poolDBValid T db)
    (ok : hybridNode acts prev db k node=true) : Dead T raw (k+1) node.ws := by
  unfold hybridNode at ok
  split at ok
  next hint h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact gurvich_dead ok.1.1 ok.1.2 ok.2
  next e b h rs he => exact covRoutedDead (node:={node with pools:=rs}) ct pd ok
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
def structPlanChunk (words : Array W) (pairs : PairDecoder) (wb pb ib ow offsets n v kw keys : Nat) :
    MapTree PlanNode :=
  indexedBalanced (fun i _ => (keys >>> (kw*i)) &&& ((1 <<< kw) - 1))
    (fun i => structPlanRead words pairs wb pb ib (packDrop (packTake ow (packDrop (ow*i) offsets)) v)) n 0 n
end MonoFront64141

namespace t3_3_11
open MonoFront64141 MonoSlice64141
def raw : List W := [33553927, 56, 448, 33553993, 146, 292]
def target : W := 33553931
def probes : List (Row × Row) := [(0, 2), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 2), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (3, 2), (3, 4), (3, 5), (3, 6), (3, 7), (3, 8)]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 4 :=
  root_lower (L:=3) (test:=brute target raw probes 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (brute_valid _ _ _ _)
end t3_3_11

namespace t3_3_29
open MonoFront64141 MonoSlice64141
def raw : List W := [33553927, 56, 448, 33553993, 146, 292]
def target : W := 33553949
def probes : List (Row × Row) := [(0, 1), (0, 5), (0, 6), (0, 7), (0, 8), (2, 1), (2, 5), (2, 6), (2, 7), (2, 8), (3, 1), (3, 5), (3, 6), (3, 7), (3, 8), (4, 1), (4, 5), (4, 6), (4, 7), (4, 8)]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 5 :=
  root_lower (L:=4) (test:=brute target raw probes 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (brute_valid _ _ _ _)
end t3_3_29

namespace t3_3_83
open MonoFront64141 MonoSlice64141
def raw : List W := [33553927, 56, 448, 33553993, 146, 292]
def target : W := 33554003
def probes : List (Row × Row) := [(0, 2), (0, 3), (0, 5), (0, 7), (0, 8), (1, 2), (1, 3), (1, 5), (1, 7), (1, 8), (4, 2), (4, 3), (4, 5), (4, 7), (4, 8), (6, 2), (6, 3), (6, 5), (6, 7), (6, 8)]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 5 :=
  root_lower (L:=4) (test:=brute target raw probes 4) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (brute_valid _ _ _ _)
end t3_3_83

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

namespace t3_4_23
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33550351,240,3840,33550609,546,1092,2184]
def target : W := 33550359
def a0 : Anchor := ⟨[0,1,3,4,5,7,8,9,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33553339,t3_3_11.target,t3_3_11.raw,[33550347,176,2816,33550609,546,2184],4,t3_3_11.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : anchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,3),(0,8),(1,3),(2,3),(4,8)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 5 1
def ne := planRead words ps 1 5 1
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
def rootNode : PlanNode := ⟨[],ps 0x1f,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 5 := root_plan (T:=target) (raw:=raw) (k:=4) (db:=db0) (tab:=v4) (acts:=acts) v4Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t3_4_23

namespace t3_4_61
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33550351,240,3840,33550609,546,1092,2184]
def target : W := 33550397
def a0 : Anchor := ⟨[0,1,2,4,5,6,8,9,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33552247,t3_3_29.target,t3_3_29.raw,[33550343,112,1792,33550609,546,1092],5,t3_3_29.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : anchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,1),(0,8),(2,1),(3,1),(4,8),(5,6)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 6 1
def ne := planRead words ps 1 6 1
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
def rootNode : PlanNode := ⟨[],ps 0x3f,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 6 := root_plan (T:=target) (raw:=raw) (k:=5) (db:=db0) (tab:=v5) (acts:=acts) v5Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t3_4_61

namespace t3_4_295
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33550351,240,3840,33550609,546,1092,2184]
def target : W := 33550631
def a0 : Anchor := ⟨[0,1,3,4,5,7,8,9,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33553339,t3_3_83.target,t3_3_83.raw,[33550347,176,2816,33550609,546,2184],5,t3_3_83.lower⟩
def a1 : Anchor := ⟨[0,2,3,8,10,11,4,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33553885,t3_3_11.target,t3_3_11.raw,[33550349,3328,208,33550609,1092,2184],4,t3_3_11.lower⟩
def a2 : Anchor := ⟨[1,2,3,5,6,7,9,10,11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],3822,t3_3_11.target,t3_3_11.raw,[14,224,3584,546,1092,2184],4,t3_3_11.lower⟩
def anchors : Array Anchor := #[a0,a1,a2,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : anchorsPass target anchors 2=true := by decide +kernel
def pd := poolChunk target anchors 2
def pe := poolRead target anchors 2
def db0 := pd 0 27 8 0x40ca0008290001033147186800030c800000080000008000000
theorem db0Ok : poolDBValid target db0 := packed_db_ok rootsOk 0 27 8 _
def pairsData : List (Row × Row) := [(0,3),(0,4),(1,3),(1,9),(2,3),(2,6),(2,10),(5,4),(5,6),(5,9),(5,10),(8,4),(8,6),(8,9),(8,10)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[240,546,1092,1268,3840,3874,3908,3942,33550351,33550591,33550609,33550833,33551861,33554191]
def nd := structPlanChunk words ps 4 15 10
def ne := structPlanRead words ps 4 15 10
theorem prev0Ok : Consistent target raw 0 .nil := trivial
def v1 : MapTree PlanNode := .nil
theorem v1Ok : Consistent target raw 1 v1 := trivial
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def j3 := hybridNode acts v2 db0 2
theorem chk3 {tab : MapTree PlanNode} (h : tab.all j3=true) : Consistent target raw 3 tab := hybridLevel (T:=target) (raw:=raw) (k:=2) (db:=db0) (acts:=acts) (prev:=v2) (tab:=tab) v2Ok db0Ok h
theorem br3 {v l r} (h : j3 v=true) (hl : Consistent target raw 3 l) (hr : Consistent target raw 3 r) : Consistent target raw 3 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=2) (db:=db0) (acts:=acts) (prev:=v2) v2Ok db0Ok h hl hr
def v3b0 := nd 6 0xf40 2 0x6b40881182b970833a049004175b84 77 0x2ffc5308dfb946d66aa2ffe9eb233baf2c0c006
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v3b0Ok : Consistent target raw 3 v3b0 := chk3 (tab:=v3b0) (by decide +kernel)
def j4 := hybridNode acts v3b0 db0 3
theorem chk4 {tab : MapTree PlanNode} (h : tab.all j4=true) : Consistent target raw 4 tab := hybridLevel (T:=target) (raw:=raw) (k:=3) (db:=db0) (acts:=acts) (prev:=v3b0) (tab:=tab) v3b0Ok db0Ok h
theorem br4 {v l r} (h : j4 v=true) (hl : Consistent target raw 4 l) (hr : Consistent target raw 4 r) : Consistent target raw 4 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=3) (db:=db0) (acts:=acts) (prev:=v3b0) v3b0Ok db0Ok h hl hr
def v4b0 := nd 9 0xeae52a71268a408200 8 0x4000307bda4352a7485032883d21b851a4a250440e98d428d251102205306e1464408c0102c3530a459403410552a9859c6841600c50e3ca5708322049008175a085 77 0xbff4bbd104eaab9668e5ffa5ae8d90d7adb8772ffd1875971afa5a98d97fe29846fdc539d3168bfef1bfef124fc4290e5ff78dff78923f6d4071ffd3d6467588900e088ffe9432c904e1acb4ed
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v4b0Ok : Consistent target raw 4 v4b0 := chk4 (tab:=v4b0) (by decide +kernel)
def j5 := hybridNode acts v4b0 db0 4
theorem chk5 {tab : MapTree PlanNode} (h : tab.all j5=true) : Consistent target raw 5 tab := hybridLevel (T:=target) (raw:=raw) (k:=4) (db:=db0) (acts:=acts) (prev:=v4b0) (tab:=tab) v4b0Ok db0Ok h
theorem br5 {v l r} (h : j5 v=true) (hl : Consistent target raw 5 l) (hr : Consistent target raw 5 r) : Consistent target raw 5 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=4) (db:=db0) (acts:=acts) (prev:=v4b0) v4b0Ok db0Ok h hl hr
def v5b0 := nd 10 0x811ae4e0d618800 6 0xa0a71140082939ad21a086a067114010a1d39086a61a81a0a71a0c95bca0244a71e421b85a1e829c47480411dcf986821682a06869c49d70808132c794a821681a16711ca0104dd3e431a85 77 0x2ffd1875971a9b45ad877fde37fde24400d4c337ff4f5919d5fa59362dbffa50cb23d90c659cadffd286591ec66d8ca56ffe9432c8f61328d6eb
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b0Ok : Consistent target raw 5 v5b0 := chk5 (tab:=v5b0) (by decide +kernel)
def j6 := hybridNode acts v5b0 db0 5
theorem chk6 {tab : MapTree PlanNode} (h : tab.all j6=true) : Consistent target raw 6 tab := hybridLevel (T:=target) (raw:=raw) (k:=5) (db:=db0) (acts:=acts) (prev:=v5b0) (tab:=tab) v5b0Ok db0Ok h
theorem br6 {v l r} (h : j6 v=true) (hl : Consistent target raw 6 l) (hr : Consistent target raw 6 r) : Consistent target raw 6 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=5) (db:=db0) (acts:=acts) (prev:=v5b0) v5b0Ok db0Ok h hl hr
def v6b0 := nd 1 0x0 1 0x282a06809c49a717b170204c4d71e421a086 76 0xffe9432c8f5e39e6142
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b0Ok : Consistent target raw 6 v6b0 := chk6 (tab:=v6b0) (by decide +kernel)
def rootNode : PlanNode := ⟨[],ps 0xa17,codes 10 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 7 := root_plan (T:=target) (raw:=raw) (k:=6) (db:=db0) (tab:=v6b0) (acts:=acts) v6b0Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t3_4_295

namespace t3_4_363
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33550351,240,3840,33550609,546,1092,2184]
def target : W := 33550699
def a0 : Anchor := ⟨[4,5,6,0,1,2,8,9,10,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],33552247,t3_3_94.target,t3_3_94.raw,[112,33550343,1792,33550609,546,1092],7,t3_3_94.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : anchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,2),(0,4),(1,2),(3,2),(5,9),(6,4),(8,4)]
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
end t3_4_363

namespace t3_5_1103
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33521695,992,31744,33522721,2114,4228,8456,16912]
def target : W := 33522767
def a0 : Anchor := ⟨[0,1,2,4,5,6,7,9,10,11,12,14,0,0,0,0,0,0,0,0,0,0,0,0,0],33545975,t3_4_295.target,t3_4_295.raw,[33521687,736,23552,33522721,2114,4228,16912],7,t3_4_295.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : anchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,4),(0,5),(1,4),(2,4),(3,4),(6,11),(10,5)]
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
end t3_5_1103

namespace t3_5_1243
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33521695,992,31744,33522721,2114,4228,8456,16912]
def target : W := 33522907
def a0 : Anchor := ⟨[0,1,2,3,5,6,7,8,10,11,12,13,0,0,0,0,0,0,0,0,0,0,0,0,0],33537519,t3_4_363.target,t3_4_363.raw,[33521679,480,15360,33522721,2114,4228,8456],8,t3_4_363.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : anchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,2),(0,5),(1,2),(3,2),(4,2),(6,11),(7,5),(10,5)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 8 1
def ne := planRead words ps 1 8 1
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
def j8 := (symJudge acts v7)
theorem chk8 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 7 j8)=true) : Consistent target raw 8 tab := level_sound (T:=target) (raw:=raw) (k:=7) (db:=db0) (tab:=tab) (next:=j8) (symValid (acts:=acts) v7Ok) db0Ok h
theorem br8 {v l r} (h : stepTest db0 target raw 7 j8 v=true) (hl : Consistent target raw 8 l) (hr : Consistent target raw 8 r) : Consistent target raw 8 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=7) (db:=db0) (next:=j8) (symValid (acts:=acts) v7Ok) db0Ok h hl hr
def v8 : MapTree PlanNode := .nil
theorem v8Ok : Consistent target raw 8 v8 := trivial
def rootNode : PlanNode := ⟨[],ps 0xff,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 9 := root_plan (T:=target) (raw:=raw) (k:=8) (db:=db0) (tab:=v8) (acts:=acts) v8Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t3_5_1243

namespace t4_4_857
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33488911,240,3840,61440,33493265,8738,17476,34952]
def target : W := 33489753
def a0 : Anchor := ⟨[4,8,0,12,5,9,1,13,6,10,2,14,4,4,4,4,4,4,4,4,4,4,4,4,4],33519479,t3_4_295.target,t3_4_295.raw,[33493265,8738,17476,112,1792,33488903,28672],7,t3_4_295.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : anchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,1),(0,12),(3,1),(4,12),(6,5),(8,12),(9,10)]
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
end t4_4_857

namespace t4_4_4697
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33488911,240,3840,61440,33493265,8738,17476,34952]
def target : W := 33493593
def a0 : Anchor := ⟨[0,4,12,8,2,6,14,10,3,7,15,11,0,0,0,0,0,0,0,0,0,0,0,0,0],33545693,t3_4_295.target,t3_4_295.raw,[33493265,17476,34952,33488909,208,53248,3328],7,t3_4_295.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : anchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,1),(0,8),(3,1),(4,8),(6,5),(9,1),(9,8),(12,8)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 8 1
def ne := planRead words ps 1 8 1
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
def j8 := (symJudge acts v7)
theorem chk8 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 7 j8)=true) : Consistent target raw 8 tab := level_sound (T:=target) (raw:=raw) (k:=7) (db:=db0) (tab:=tab) (next:=j8) (symValid (acts:=acts) v7Ok) db0Ok h
theorem br8 {v l r} (h : stepTest db0 target raw 7 j8 v=true) (hl : Consistent target raw 8 l) (hr : Consistent target raw 8 r) : Consistent target raw 8 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=7) (db:=db0) (next:=j8) (symValid (acts:=acts) v7Ok) db0Ok h hl hr
def v8 : MapTree PlanNode := .nil
theorem v8Ok : Consistent target raw 8 v8 := trivial
def rootNode : PlanNode := ⟨[],ps 0xff,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 9 := root_plan (T:=target) (raw:=raw) (k:=8) (db:=db0) (tab:=v8) (acts:=acts) v8Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t4_4_4697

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

namespace t3_4_362
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33550351,240,3840,33550609,546,1092,2184]
def target : W := 362
def a0 : Anchor := ⟨[5,4,6,9,8,10,1,0,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],33552247,t3_3_85.target,t3_3_85.raw,[112,1792,33550343,546,33550609,1092],6,t3_3_85.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : anchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(1,0),(1,9),(3,0),(5,9),(6,4),(8,0),(8,9)]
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
def rootNode : PlanNode := ⟨[],ps 0x7f,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 7 := root_plan (T:=target) (raw:=raw) (k:=6) (db:=db0) (tab:=v6) (acts:=acts) v6Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t3_4_362

namespace t4_4_4970
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33488911,240,3840,61440,33493265,8738,17476,34952]
def target : W := 4970
def a0 : Anchor := ⟨[0,1,3,8,9,11,12,13,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33536779,t3_3_94.target,t3_3_94.raw,[33488907,2816,45056,33493249,8706,34824],7,t3_3_94.lower⟩
def a1 : Anchor := ⟨[4,5,6,8,9,10,12,13,14,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],30576,t3_3_94.target,t3_3_94.raw,[112,1792,28672,4368,8736,17472],7,t3_3_94.lower⟩
def a2 : Anchor := ⟨[1,9,13,5,0,8,12,4,3,11,15,7,1,1,1,1,1,1,1,1,1,1,1,1,1],33536955,t3_4_363.target,t3_4_363.raw,[8738,33493265,34952,33488907,2816,45056,176],8,t3_4_363.lower⟩
def a3 : Anchor := ⟨[5,9,13,1,4,8,12,0,6,10,14,2,5,5,5,5,5,5,5,5,5,5,5,5,5],33519479,t3_4_363.target,t3_4_363.raw,[8738,33493265,17476,112,1792,28672,33488903],8,t3_4_363.lower⟩
def a4 : Anchor := ⟨[0,1,2,3,4,5,6,7,12,13,14,15,0,0,0,0,0,0,0,0,0,0,0,0,0],33550591,t3_4_362.target,t3_4_362.raw,[33488911,240,61440,33493009,8226,16452,32904],7,t3_4_362.lower⟩
def a5 : Anchor := ⟨[1,5,9,13,2,6,10,14,3,7,11,15,1,1,1,1,1,1,1,1,1,1,1,1,1],61166,t3_4_295.target,t3_4_295.raw,[8738,17476,34952,14,224,3584,57344],7,t3_4_295.lower⟩
def a6 : Anchor := ⟨[5,4,6,13,12,14,1,0,2,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],33517687,t3_3_85.target,t3_3_85.raw,[112,28672,33488903,8226,33493009,16452],6,t3_3_85.lower⟩
def a7 : Anchor := ⟨[1,2,3,5,6,7,13,14,15,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],57582,t3_3_29.target,t3_3_29.raw,[14,224,57344,8226,16452,32904],5,t3_3_29.lower⟩
def a8 : Anchor := ⟨[5,6,7,9,10,11,13,14,15,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],61152,t3_3_11.target,t3_3_11.raw,[224,3584,57344,8736,17472,34944],4,t3_3_11.lower⟩
def a9 : Anchor := ⟨[8,9,10,0,1,2,12,13,14,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8],33519367,t3_3_83.target,t3_3_83.raw,[1792,33488903,28672,33493249,8706,17412],5,t3_3_83.lower⟩
def a10 : Anchor := ⟨[8,9,11,4,5,7,12,13,15,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8],48048,t3_3_83.target,t3_3_83.raw,[2816,176,45056,4368,8736,34944],5,t3_3_83.lower⟩
def a11 : Anchor := ⟨[1,0,3,13,12,15,5,4,7,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],33534139,t3_3_85.target,t3_3_85.raw,[33488907,45056,176,8226,33493009,32904],6,t3_3_85.lower⟩
def a12 : Anchor := ⟨[1,3,2,9,11,10,13,15,14,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],60942,t3_3_11.target,t3_3_11.raw,[14,3584,57344,8706,34824,17412],4,t3_3_11.lower⟩
def anchors : Array Anchor := #[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a0,a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : anchorsPass target anchors 4=true := by decide +kernel
def pd := poolChunk target anchors 4
def pe := poolRead target anchors 4
def db0 := pd 0 40 27 0x40cc2a400071c60a400061c60a038a51cc1b300051c60a438a714623300051c60a000000020950000000007312714a4b339a51cc1b300051cc1a3000614a2a5000000829600061440a500061c20a500061ca1a50006146225000000a195000714622300000000050000006094000000c1930000006192000000609000000000010000000000
theorem db0Ok : poolDBValid target db0 := packed_db_ok rootsOk 0 40 27 _
def db1 := pd 28 40 26 0x38a30cc1b300020c40a538251c60b000030c20a500062c60a000030cc1a300062cc1a300062c61a200031460a020261460b000000040950000006215000714a4a339a51c61b238641482b220640ca1b038251c61b200041482a20000000008000000621138a51c61b231261460b0000000a29500040ca1a000051c61a200061460a0
theorem db1Ok : poolDBValid target db1 := packed_db_ok rootsOk 28 40 26 _
def db2 := MapTree.node 27 (pe 0x8198).1 db0 db1
theorem db2Ok : poolDBValid target db2 := ⟨readPass rootsOk 0x8198,db0Ok,db1Ok⟩
def db3 := pd 55 51 26 0x20a415280000051c61a5000000e2941480000000000008000000000001800000414a2a2182100c38c3847042018718300e084030e30e110108061c60c0000100c38c36400020187182c0000002065150000206414a0b200040ce29416600080983306cc0000020a415300000060cc1a3000000c18c34400080983186c80000038a50518000000008291000714618c364000000c3186880000030e30d100020a714a0b3
theorem db3Ok : poolDBValid target db3 := packed_db_ok rootsOk 55 51 26 _
def db4 := pd 82 29 26 0x619434a000829b20650d09471868cc28c142000619400060c90001864c000c12271ca0a3306615180028248001052060c40a228e52500c3186940008124000a49038e525198b30a8c00083200006195000504a00030a4ce394246000000a
theorem db4Ok : poolDBValid target db4 := packed_db_ok rootsOk 82 29 26 _
def db5 := MapTree.node 81 (pe 0x9).1 db3 db4
theorem db5Ok : poolDBValid target db5 := ⟨readPass rootsOk 0x9,db3Ok,db4Ok⟩
def db6 := MapTree.node 54 (pe 0x414a0a2).1 db2 db5
theorem db6Ok : poolDBValid target db6 := ⟨readPass rootsOk 0x414a0a2,db2Ok,db5Ok⟩
def db7 := pd 109 40 26 0x62cc1a200031460a1000000819c000414a2a400061c61a300061c60a138a51cc1b200060c61a300051c60a1312714a4b239a51cc1b200051cc1a220261460b1000000811528e60482b339a51c61b300061c812538641482b300061c61a438251c61b320640ca1b100041482a3000000000c00051c61a4000000621038a51c61b3
theorem db7Ok : poolDBValid target db7 := packed_db_ok rootsOk 109 40 26 _
def db8 := pd 136 51 26 0x414a800000000c19400000000185240000010528a8c6084030e30e19c108061c60c1382100c38c38640420187183040004030e30d980008061c60b10000008194542000819c5282c80010130660d9000206414a0b3000404c18c3660000010520aac0000030660d1000000414a0a3000414e294164000e28c3306c80000018660d1000000714a0a2000714618c3660000018b182840000018630d1800000714a4a2
theorem db8Ok : poolDBValid target db8 := packed_db_ok rootsOk 136 51 26 _
def db9 := MapTree.node 135 (pe 0x62c61a3).1 db7 db8
theorem db9Ok : poolDBValid target db9 := ⟨readPass rootsOk 0x62c61a3,db7Ok,db8Ok⟩
def db10 := pd 163 29 26 0xc426000c294000514900028a40001452860482a318250d09472828c001052851ca1233064151947286840010526000a19100000021c728288001422660cc2a200050499831028ca39494251c20a5000204980029244e39494462cc2a2
theorem db10Ok : poolDBValid target db10 := packed_db_ok rootsOk 163 29 26 _
def db11 := pd 190 29 26 0x609414660482a118250510c328288619414660482a000052490002924ca39494462c82a218250d018120a880014526000a29128e505118320a88419454a000829230631119472928cc590546000000618a50d08000002c629434051ca1a0
theorem db11Ok : poolDBValid target db11 := packed_db_ok rootsOk 190 29 26 _
def db12 := MapTree.node 189 (pe 0xa190).1 db10 db11
theorem db12Ok : poolDBValid target db12 := ⟨readPass rootsOk 0xa190,db10Ok,db11Ok⟩
def db13 := MapTree.node 162 (pe 0x4191).1 db9 db12
theorem db13Ok : poolDBValid target db13 := ⟨readPass rootsOk 0x4191,db9Ok,db12Ok⟩
def db14 := MapTree.node 108 (pe 0x31261460b1).1 db6 db13
theorem db14Ok : poolDBValid target db14 := ⟨readPass rootsOk 0x31261460b1,db6Ok,db13Ok⟩
def pairsData : List (Row × Row) := [(1,0),(1,2),(1,13),(1,14),(3,0),(3,2),(3,4),(3,7),(3,10),(3,11),(3,14),(5,4),(5,7),(5,13),(5,15),(6,0),(6,2),(6,4),(6,7),(6,10),(6,11),(6,15),(8,0),(8,2),(8,4),(8,7),(8,10),(8,11),(9,10),(9,11),(9,13),(9,14),(9,15),(12,0),(12,2),(12,4),(12,7),(12,13)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[8,10,240,3840,4104,4160,7944,8000,8738,12842,12898,17476,20292,24396,26214,28518,30318,34952,35064,36744,36856,40904,43690,44970,47850,61440,61986,62532,63078,63624,64170,65280,65348,65416,33488911,33493265,33493279,33493489,33496863,33497073,33502015,33502195,33506383,33509199,33513461,33529759]
def nd := structPlanChunk words ps 6 38 10
def ne := structPlanRead words ps 6 38 10
theorem prev0Ok : Consistent target raw 0 .nil := trivial
def v1 : MapTree PlanNode := .nil
theorem v1Ok : Consistent target raw 1 v1 := trivial
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def j4 := hybridNode acts v3 db14 3
theorem chk4 {tab : MapTree PlanNode} (h : tab.all j4=true) : Consistent target raw 4 tab := hybridLevel (T:=target) (raw:=raw) (k:=3) (db:=db14) (acts:=acts) (prev:=v3) (tab:=tab) v3Ok db14Ok h
theorem br4 {v l r} (h : j4 v=true) (hl : Consistent target raw 4 l) (hr : Consistent target raw 4 r) : Consistent target raw 4 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=3) (db:=db14) (acts:=acts) (prev:=v3) v3Ok db14Ok h hl hr
def v4b0 := nd 10 0xa8e58835c25dd2c3849612c00 10 0xed4a16518ac15287129da962ca30d62079625134a338460aa40f2c4a26b06708c14ca943894ef4a16518af392860a9de942ca415c5a50c151352850462a04c8184a26a58a08c33881a40948d4b1411866903481291a94282314c2640c25 76 0xfe8e9cfba3471c56ef9fe8e9cfa165ed917e39fe8e9cf93bf82799797fe8e9cf837fb72cf6d77f4dfce309b3374544e7f4dfcd8bb3f101644e7f4d5fd9c7fb77314b47f4d5fd9291a039909c7f4d5fd8f5f8fd26a727f4d5fd8aa77b0f475a
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v4b0Ok : Consistent target raw 4 v4b0 := chk4 (tab:=v4b0) (by decide +kernel)
def j5 := hybridNode acts v4b0 db14 4
theorem chk5 {tab : MapTree PlanNode} (h : tab.all j5=true) : Consistent target raw 5 tab := hybridLevel (T:=target) (raw:=raw) (k:=4) (db:=db14) (acts:=acts) (prev:=v4b0) (tab:=tab) v4b0Ok db14Ok h
theorem br5 {v l r} (h : j5 v=true) (hl : Consistent target raw 5 l) (hr : Consistent target raw 5 r) : Consistent target raw 5 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=4) (db:=db14) (acts:=acts) (prev:=v4b0) v4b0Ok db14Ok h hl hr
def v5b0 := nd 10 0x2d09fe2e7756845ca214400 9 0x76a4cb28c178c2240c2613528504839c4482061311a9428241cc22410309964625a8106592448184d38d922c010402ae594038b2640c252352c504829640d206134e3638b004100aa16546e2c81a409564625a818af39186102cb2312d40c57168c30816 75 0x7f4d5fe7a70920aa0d3fe9abfb24713be82d67fd357f6258901ce4bc7fa6afec44150050f29ff4d5fd87e37863ae5afe9abfb0e0a5b7c0de3fd357f61bdd0035cf6bfa6aabf9d0a890249aff4d5574eba0ead5935
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b0Ok : Consistent target raw 5 v5b0 := chk5 (tab:=v5b0) (by decide +kernel)
def v5b1 := nd 10 0xe9353ab25b6850414400 8 0x47a58d1903693388902613928504a2b499d206135401000000000100000000024a887905b1a4ce90251352c50462c271120613519458b0062000000008000000110002c8ad0d26611204c0000000000001000000020c0079d7b9a4cc9025a32891401080000000200000004840073aa742611204ab2312d408378e2240c26 75 0xfe9abfd31ad15b7242bfd357fa61154396d4cffa6aff4c1bb19a910e7f4d5fe9194c87b9533fe9abfd20005ab61ca7fd357fa3d8416d2796bfa6aff44583ea53f2d7f4d5fe8346ef8b2495
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b1Ok : Consistent target raw 5 v5b1 := chk5 (tab:=v5b1) (by decide +kernel)
def v5b2d := ne 0x56610000000001000000000243aa599431e3a40c25
def v5b2 := planBranch v5b2d v5b0 v5b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b2Ok : Consistent target raw 5 v5b2 := br5 (v:=v5b2d) (by decide +kernel) v5b0Ok v5b1Ok
def v5b3 := nd 10 0x935e6655443cca214400 8 0x164625a8106f34748184d598400000ea9665ac79c903094ef49965202f34648184c26a58a09057d63a40c263b52659440beb18448132c8c4b5020de58e9030984d4b1411070a6711204c26a58a08837d33889026 75 0xfe9abfeb8060e89292bfd357fd5cb09db79273fa6affa99654e20869ff4d5fedb97162427b3fe9abfda6a3e53301a7fd357fb3b7f228a21b7fa6aff5f7433ce7345ff4d5febd51dc2e1533
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b3Ok : Consistent target raw 5 v5b3 := chk5 (tab:=v5b3) (by decide +kernel)
def v5b4 := nd 10 0x96e0a655443cca214400 8 0x9c71c160082017900ea548952871289a519c2405120794389a71c685802080584e3a952240f2c4ab2312d40c579c9030a26591896a041bce35206132c8c4b5020dc6969030984e4a14128af3a748184c47a58d18c371a4c89026 76 0xfe8e9cf7d3078e501d7fe8e9cf7c4e290e2ceefe8e9cf7c403b5d99d7fe8e00250db28cb99347f4d600308766cdc4957f4d5ff8ba0245ad4957f4d5ff6dae7a1df40b7f4d5ff6d5aea64c215
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b4Ok : Consistent target raw 5 v5b4 := chk5 (tab:=v5b4) (by decide +kernel)
def v5b5d := ne 0x27a50a090571a4e40c26
def v5b5 := planBranch v5b5d v5b3 v5b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b5Ok : Consistent target raw 5 v5b5 := br5 (v:=v5b5d) (by decide +kernel) v5b3Ok v5b4Ok
def v5b6d := ne 0x77b0c229416963240c26
def v5b6 := planBranch v5b6d v5b2 v5b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b6Ok : Consistent target raw 5 v5b6 := br5 (v:=v5b6d) (by decide +kernel) v5b2Ok v5b5Ok
def v5b7 := nd 10 0x39ebae9a925903cca214400 9 0x17604000000000400000000085c08e65686963258968bbd8500420000000080000001090034e2dd02644b1289cc19c2505a4ce9438984d48d41182e2644a1c4d46516280210000000040000000a000064568693308962600000000000008000000106003eeadcd2664b12acec4b50315c2250e2018ed4a16520eb1128a1c4c26946709014c89450e26 76 0xfe8e9d0815586fc9615fe8e9d080b6b0a0c6b3fe8e9d06b635e41bd8cfe8e9d0672ba6117d8cfe8e9d0631e3ab716acfe8e9d0627f1310a6b3fe8e9d039ca19471f0cfe8e9cfa10b14697450fe8e9cf8234a07d84ee
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b7Ok : Consistent target raw 5 v5b7 := chk5 (tab:=v5b7) (by decide +kernel)
def v5b8 := nd 10 0xa363c7ad9a524f814400 8 0xed4b16510702c6112c4c76a58b28837d630896263b52c59462c0b11287132cec4b5020dc58e9438984d48d41102fa67112c4cb3b12d40837162250e269c420000000002000000000427449329638b4a1c4a77258d30c36963089626 76 0xfe8e9d0a73b0f95b5c8fe8e9d0a66ffff5892cfe8e9d09f9b123d492cfe8e9d095e73ae0806afe8e9d0906fe98a1d8cfe8e9d0860219fd6ceefe8e9d08562f256fcf5fe8e9d081f4aea3060e
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b8Ok : Consistent target raw 5 v5b8 := chk5 (tab:=v5b8) (by decide +kernel)
def v5b9d := ne 0x77a50b29456963250e26
def v5b9 := planBranch v5b9d v5b7 v5b8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b9Ok : Consistent target raw 5 v5b9 := br5 (v:=v5b9d) (by decide +kernel) v5b7Ok v5b8Ok
def v5b10 := nd 10 0x935fc6ad5a3cca214400 8 0xef4a16528ae36b4a1c4cb3b12d408371a5a50e2613d2350480b8d27287132cec4b5020de68e94389a710800001d12eca58f39287129dc9634c30de68c225898ef4a16520af3464a1c4c76a58b28c57d63a50e26 76 0xfe8e9d16487dcddf3a8fe8e9d15ebe31b6dceefe8e9d13fe7bdcaed8cfe8e9d12f2114a09ceefe8e9d12a4a34c9ecf5fe8e9d126dbf115f60efe8e9d1264ab720192cfe8e9d0aeb52380300c
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b10Ok : Consistent target raw 5 v5b10 := chk5 (tab:=v5b10) (by decide +kernel)
def v5b11 := nd 10 0x8dde6655443cca214400 8 0x6bcc101481be9575111b01ac19c2505c4699438980d60ce1282d226532c4c27b067094169132796266b8c520441bea255111b11ac308a505a4cba240988d61845282f17448184c77b0c229416932e69026 77 0xbf1e6bb9768fbbfd3ffdf7d8154533eda700aeefbec0aa2184968337b77de71056579d4a35fb37f607cb226e97a2ca933fad1067e898983d00c9fd68833c92d157da564fea536432e62fa2cab2
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b11Ok : Consistent target raw 5 v5b11 := chk5 (tab:=v5b11) (by decide +kernel)
def v5b12d := ne 0xb3b12d408379c6a50e26
def v5b12 := planBranch v5b12d v5b10 v5b11
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b12Ok : Consistent target raw 5 v5b12 := br5 (v:=v5b12d) (by decide +kernel) v5b10Ok v5b11Ok
def v5b13d := ne 0x77a50b29457164650e26
def v5b13 := planBranch v5b13d v5b9 v5b12
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b13Ok : Consistent target raw 5 v5b13 := br5 (v:=v5b13d) (by decide +kernel) v5b9Ok v5b12Ok
def v5b14d := ne 0xb3b12d408344a2250e26
def v5b14 := planBranch v5b14d v5b6 v5b13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b14Ok : Consistent target raw 5 v5b14 := br5 (v:=v5b14d) (by decide +kernel) v5b6Ok v5b13Ok
def j6 := hybridNode acts v5b14 db14 5
theorem chk6 {tab : MapTree PlanNode} (h : tab.all j6=true) : Consistent target raw 6 tab := hybridLevel (T:=target) (raw:=raw) (k:=5) (db:=db14) (acts:=acts) (prev:=v5b14) (tab:=tab) v5b14Ok db14Ok h
theorem br6 {v l r} (h : j6 v=true) (hl : Consistent target raw 6 l) (hr : Consistent target raw 6 r) : Consistent target raw 6 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=5) (db:=db14) (acts:=acts) (prev:=v5b14) v5b14Ok db14Ok h hl hr
def v6b0 := nd 11 0x8baf2d902823da5544c800 8 0x4e3465174551b439a352b63440466000000008000000130003cebdcca6611204d49ce3440ec2016418022c8b90d2261120613d274bd2d38d285c6d10016301211ef5ce6913240c269c699a8eac274b9004c842a079d53a12c890309a71a4e981d5480028421453c8a98e9c448184d5155738d7a4bb201a421973ccad0f16448184d49d374cce3445306aa8d12003a620423cea9ce98448184d38d8b518e228a5018210ab96504e2c89040c26 75 0xfe9abfd14a0b4c4e8e3fd357fa26fb730eb1abfa6aff448fda8e9e38ff4d5fe85fa684f7871fe9abfcfa5cbd274067fd357f9deb23d7c1f4ffa6aff3a2c00898e38ff4d5fd869e3dc7f9f1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b0Ok : Consistent target raw 6 v6b0 := chk6 (tab:=v6b0) (by decide +kernel)
def v6b1 := nd 10 0xef766c3e7a88d3e27c00 8 0xaeeab9c6ba24f20184000000800000000119973ccbd0d2c5c8184c76a4cb28c165630890309c4d4a14118aca671120613ce345d38396900050862887905b194ce22409964625a8106d2271120613ce349d6b4a13717e4006880000010000000002428a791731a44e90309aab9c69fa589f3201c418002c8ad0d2659120613d2d51ce35092716401421e8a1e41686932c89026 75 0xfe9abfd5702c94b0fa7fd357faa4d2effbdbabfa6aff499a52c9c5a57f4d5fe9326b7e2f833fe9abfd252a74886059fd357fa47d84a7700cffa6aff46a50c3004357f4d5fe8d3c2aaf7553
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b1Ok : Consistent target raw 6 v6b1 := chk6 (tab:=v6b1) (by decide +kernel)
def v6b2d := ne 0x5575552d38d40585a089001e302281e75ee6932e40c26
def v6b2 := planBranch v6b2d v6b0 v6b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b2Ok : Consistent target raw 6 v6b2 := br6 (v:=v6b2d) (by decide +kernel) v6b0Ok v6b1Ok
def v6b3 := nd 11 0x836f11b6ad54fc6a06c800 8 0x557388a0062000000000020000111902ccad0fac59120613ac8c4b5020de58b2240c271352c50462be89c448184f4cce351d4c4f2801a431103ce21d0a6591204cb2312d408365638890309e929c69faa09d900b200000000400000009ca81e71ee7d32c89026aca71ac472d201c4000000800000000131d52ccb18cac748184d494e3445204c9900e2000000004000000094a12e75ce7d13089026 75 0xfe9abfda137bb3cf5d5fd357fb0f9240736e93fa6aff5b8845cb59a57f4d5feb34e0770c9c9fe9abfd641632fef559fd357fac6ddf007e1c7fa6aff58b5f8ec8559ff4d5feae2c40659c71
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b3Ok : Consistent target raw 6 v6b3 := chk6 (tab:=v6b3) (by decide +kernel)
def v6b4 := nd 10 0xc3a948f5e6520f126800 8 0x76a4cb290378c2230c289f31bac5803174d98e656878c2230a26591896a083b8446185100eb2312d408371a44890309ec1a4e71a509de40013202a29ec5cc71a4640c26591896a041bce96448184eb2312d408379a2c890309ec0a8e71af491b900f200cb9e65e879a2e40c26 76 0xfe8df5a1094bd129e13fe8df5a1086cf620afcfe8df59fcd036f313f37f4d5ff671999cd602c7f4d5ff667a7226f0337f4d5ff62b3419847427f4d5ff5107cebee7cc7f4d5ff5068a71877d3
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b4Ok : Consistent target raw 6 v6b4 := chk6 (tab:=v6b4) (by decide +kernel)
def v6b5d := ne 0x1da9328a20595d32c89027
def v6b5 := planBranch v6b5d v6b3 v6b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b5Ok : Consistent target raw 6 v6b5 := br6 (v:=v6b5d) (by decide +kernel) v6b3Ok v6b4Ok
def v6b6d := ne 0x2c8c4b5020da58b2240c27
def v6b6 := planBranch v6b6d v6b2 v6b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b6Ok : Consistent target raw 6 v6b6 := br6 (v:=v6b6d) (by decide +kernel) v6b2Ok v6b5Ok
def v6b7 := nd 11 0x878e0995a582fa4982b800 8 0x9e60b46505a48e2230e27b7f281400c4000001000000000352ead317b1a48e8c38984d48d4120309c44618513d1945ce239900308000000010000000310205915a1a4cc2230a27cfa8acc671276320204000000008000000186103ceadcd26646144c26a46b08c174f3088c289e8cd06711d4c807100000000200000007a44073ab742611185132c8c4b50315e3888c30a27 76 0xfe8df5a2919a7ac2cd5fe8df5a287a8005bcdcfe8df5a27b8f3839273fe8df5a262458630b93fe8df5a258530bc9b9afe8df5a1faeb8b39d0ffe8df5a1ed4a8527b9afe8df5a196b1a9321d5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b7Ok : Consistent target raw 6 v6b7 := chk6 (tab:=v6b7) (by decide +kernel)
def v6b8 := nd 10 0xd568a8cddc6152e15c00 8 0xb7671cc6eb2672018400000080000000018bb31ccad0d2c646144d9fce3458e2402880000000100000003322079c5ba04c88c28984d48d41182e267111851389e60b46505c48e2230e2713d2168ca0b499c446144e27246a09816933a30c289f3ea2f289c49cc806100000020000000006b574f20b63499d1851309a91a82405c4c88c30a27 76 0xfe8df5a445ba4a88afcfe8df5a43bcce4cbb9afe8df5a3aa81e9662d1fe8df5a34c7105f0051fe8df5a2efab5e38f55fe8df5a2e697bedb273fe8df5a2e5b8e3d1f5cfe8df5a2a31c3bd7273
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b8Ok : Consistent target raw 6 v6b8 := chk6 (tab:=v6b8) (by decide +kernel)
def v6b9d := ne 0x67da38b00414cae9e416c7132230a26
def v6b9 := planBranch v6b9d v6b7 v6b8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b9Ok : Consistent target raw 6 v6b9 := br6 (v:=v6b9d) (by decide +kernel) v6b7Ok v6b8Ok
def v6b10 := nd 10 0xb66828add45f52615c00 8 0x591896a062b8b1d186144e26a46a08c18533888c289c4d48d41182fa67111851389a91bc2305c4d12230a2713cc168ca0be91c4461c4eb2312d40c57162230c289edd9c6b41d1280710000002000000000667d4b329638b46185131dc92b4c40da58c2230a27 76 0xfe8df5a58ed588c7551fe8df5a550c92a4e3cbfe8df5a537607361273fe8df5a51362496cecbfe8df5a4d94f8feaff3fe8df5a490837a961d5fe8df5a48691002f1dcfe8df5a44facc4efaf5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b10Ok : Consistent target raw 6 v6b10 := chk6 (tab:=v6b10) (by decide +kernel)
def v6b11 := nd 10 0xb2a0a6cd5c414ae15c00 8 0x76a4ca28c36d74c88c289eb29c450031000000400010100080e814652c7d63a30c289c4d28c81102fa891644713ac8c4b50315c5918c30a273b52659461c0b18446144e76a4cb28c37d63088c289d64625a818af2c746185139da932ca40e05888c30a27 76 0xfe8df5a775ad551256bfe8df5a71bb412c24f3fe8df5a6fb8924f80d9fe8df5a6f7b5e8ce14bfe8df5a6a412d41aaaffe8df5a69761da17e13fe8df5a6503f3aa85adfe8df5a62a12fe93e13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b11Ok : Consistent target raw 6 v6b11 := chk6 (tab:=v6b11) (by decide +kernel)
def v6b12d := ne 0x1da932ca30de58c2230a27
def v6b12 := planBranch v6b12d v6b10 v6b11
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b12Ok : Consistent target raw 6 v6b12 := br6 (v:=v6b12d) (by decide +kernel) v6b10Ok v6b11Ok
def v6b13d := ne 0x1de932ca60da58c8c30a27
def v6b13 := planBranch v6b13d v6b9 v6b12
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b13Ok : Consistent target raw 6 v6b13 := br6 (v:=v6b13d) (by decide +kernel) v6b9Ok v6b12Ok
def v6b14d := ne 0x1a9565944e24e5900e20000004000000000f0fa96652c78e8c30a26
def v6b14 := planBranch v6b14d v6b6 v6b13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b14Ok : Consistent target raw 6 v6b14 := br6 (v:=v6b14d) (by decide +kernel) v6b6Ok v6b13Ok
def v6b15 := nd 10 0xaa6527eda4534f615c00 8 0x1352350460b8da6446144eb2312d40c579d3a30c289c4f485a3202e349911851389e91a82505c6938c30a273b52659461bce98446144eb2312d40c579a3a30c289f52acb569c49f62c80a1207d4b32963ce46185131dc92b4c40de68c2230a27 76 0xfe8df5b0948c093d60ffe8df5b03d2a525f14bfe8df5b037f156cbf55fe8df5b02eddb76e273fe8df5afb8d819b4a6bfe8df5af227324c91d5fe8df5aed505275e1dcfe8df5ae9e20ec1eaf5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b15Ok : Consistent target raw 6 v6b15 := chk6 (tab:=v6b15) (by decide +kernel)
def v6b16 := nd 11 0x86ecd54b1f828e2b82b800 8 0xaaf00bbe71bf8b0b68800c181120dbabf34997287134e346517455d5741a46ab63440466000000008000000148003eeadcca66112c4d49ce3445de4ed900e2240016456869130894389eefbc271bb4985e4013225908e45686913089626a4ef9bbe71bb0b8d044800e180980fbab734899287134e38c5e0388a294060812f221d4a9122514389964625a818af38d4618513ac8c4b50315c6d68c30a27 76 0xfe8e9d05fc8fe15a0cafe8e9d05d6e67be7ccafe8e9d05cdcea1fb4c3fe8e9d05ccefc6f21acfe8e9d05c3dc27944cafe8e9cf7be562358feefe8df5bc6ab91d5c1d5fe8df5b278dfa89e88f
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b16Ok : Consistent target raw 6 v6b16 := chk6 (tab:=v6b16) (by decide +kernel)
def v6b17d := ne 0x2c8c4b50315c6968c30a27
def v6b17 := planBranch v6b17d v6b15 v6b16
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b17Ok : Consistent target raw 6 v6b17 := br6 (v:=v6b17d) (by decide +kernel) v6b15Ok v6b16Ok
def v6b18 := nd 10 0xdeb23b32758794722c00 8 0x9c6f4bc2fa274b9004c812c069d5ba044894389967625a8106e227112871389a91ac2205944f30896271352350460b299c44a1c4eb3b12d408369138894389edf9c693c2c93c80610000002000000000525e4fa2b63489d28713557825e938d3f809aaa344800e982120d3ab736991287135dd49ce238400a204bc9e456c7112250e26 76 0xfe8e9d07a75600964cafe8e9d07160b0530c01fe8e9d06c5fa3bf9e3ffe8e9d06652b2ef93a3fe8e9d065b347a03885fe8e9d065141ff9c88cfe8e9d06147e885c0cafe8e9d060dc67c9888c
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b18Ok : Consistent target raw 6 v6b18 := chk6 (tab:=v6b18) (by decide +kernel)
def v6b19 := nd 11 0x8cae597f2273244ec2b800 8 0x14fce3495f8497201a40000000080000001094836e6dcfa65912c4d594e3850e9640388000001000000000293a24d94b1958e94389a71bd2f0bc89e500348924009d5ba044c22589a929c688bdc9ac80610000000020000000525807bab73e89844b134e355e023aa900050813026995a1b58894389967625a8106d2c59128713d5738dfd87131194a80c9000000200000000042604db2b434b17287131da942ca315958c2250e27 76 0xfe8e9d084d5895e00cafe8e9d08489ff35130cfe8e9d082155d61d166fe8e9d0814a4dc1a4cafe8e9d0801e5c71b02cfe8e9d07f3e99a80025fe8e9d07e9f7201902cfe8e9d07c52c95aff43
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b19Ok : Consistent target raw 6 v6b19 := chk6 (tab:=v6b19) (by decide +kernel)
def v6b20d := ne 0x9c68cb9c79a40013224c08e65686563089626
def v6b20 := planBranch v6b20d v6b18 v6b19
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b20Ok : Consistent target raw 6 v6b20 := br6 (v:=v6b20d) (by decide +kernel) v6b18Ok v6b19Ok
def v6b21d := ne 0x2ab9c69f1e4402c89010491da1a4cb2250e27
def v6b21 := planBranch v6b21d v6b17 v6b20
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b21Ok : Consistent target raw 6 v6b21 := br6 (v:=v6b21d) (by decide +kernel) v6b17Ok v6b20Ok
def v6b22 := nd 10 0xd52fda9a0c6d51730000 8 0x1da1308a405d2c89a40c2759d896a041b8da244a1c4eb3b12d408371a44894389f12bc271c4c91b900f200bc9f456c71a4650e2659d896a041bcd1644a1c4f8ad5738dfc4ef20009900e04db2bc3cd17287131da962ca315f58b2250e27a4e711400c4000000000000400282a05115b1f44e2250e27 76 0xfea536417dd2b0148c9fe8e9d1400152507f3ffe8e9d13a37a7296885fe8e9d139987f82f88cfe8e9d12425dc1af025fe8e9d12386b474802cfe8e9d0a3b9eafa8343fe8e9d08a2e98f2bba3
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b22Ok : Consistent target raw 6 v6b22 := chk6 (tab:=v6b22) (by decide +kernel)
def v6b23 := nd 10 0x9de0a6cd5c414ae15c00 8 0x15ddba280188000002000000000626d4bb39c34b551861359e10001526a5314e1a4aa2230d88d19845282cac5d12061391a1308a20594cba08902723586114c0b4897448184e4684c228c174ba0890309ced09845182fa2591348139da1308a30594cb2269027 76 0xfec0f9616ca2ca39960fec0f95f2a3e4762460feb441a135ab4b328c9feb4419f5157abd1649feb4419f3e4d577de49feb4419df1d216dbe49fea536451b16a53c8c9fea53642dd58450a0c9
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b23Ok : Consistent target raw 6 v6b23 := chk6 (tab:=v6b23) (by decide +kernel)
def v6b24d := ne 0x1dec308a605a44b9a40c27
def v6b24 := planBranch v6b24d v6b22 v6b23
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b24Ok : Consistent target raw 6 v6b24 := br6 (v:=v6b24d) (by decide +kernel) v6b22Ok v6b23Ok
def v6b25 := nd 10 0x9860a6cd5c414ae15c00 8 0x134a338480b68913ca1c4e27b06709816912e794389c4d28ce1182ca26113cb139da1308a2059b532c890273b86569880beb54446184e770cad3101796a888c309dae3148118aca89544461b9dc32b4c405a5aa2230c27 77 0xbef3882b221550c3ce55f79c4158b0efea1672afbce20ac0d252a26b94ff0559eef1134be16c97f607cb1df252ce463bbfb03e58bcb5606bb4c5fd81f2c357ff156167afec0f961769544a0959
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b25Ok : Consistent target raw 6 v6b25 := chk6 (tab:=v6b25) (by decide +kernel)
def v6b26 := nd 10 0x20a6cd5c414ae15c00 7 0x7684c028817d1aea22309daf3040528aca55d44461b89a519c2205946c3089627034c338480b289d4ca1c4e06946708c16d1a4894389c0d60ce1302d225d32871381a519c2205944ca489627 77 0x5f8f35dcb9c6d47ea25afc79aee096981ca3c2d7e16ef65739bf1bd38abefb02a89fb61bd0c695f7d81543e2c82dad7cafbec0aa1c186c8d2be57df60550bb19fef71f2
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b26Ok : Consistent target raw 6 v6b26 := chk6 (tab:=v6b26) (by decide +kernel)
def v6b27d := ne 0x9a519c2305f44b2279627
def v6b27 := planBranch v6b27d v6b25 v6b26
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b27Ok : Consistent target raw 6 v6b27 := br6 (v:=v6b27d) (by decide +kernel) v6b25Ok v6b26Ok
def v6b28d := ne 0x138d9d678e9008254b814552a7d2a888c36
def v6b28 := planBranch v6b28d v6b24 v6b27
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b28Ok : Consistent target raw 6 v6b28 := br6 (v:=v6b28d) (by decide +kernel) v6b24Ok v6b27Ok
def v6b29d := ne 0x2cec4b5020d958e2250e27
def v6b29 := planBranch v6b29d v6b21 v6b28
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b29Ok : Consistent target raw 6 v6b29 := br6 (v:=v6b29d) (by decide +kernel) v6b21Ok v6b28Ok
def v6b30d := ne 0x1de932ca50de68c8c30a27
def v6b30 := planBranch v6b30d v6b14 v6b29
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b30Ok : Consistent target raw 6 v6b30 := br6 (v:=v6b30d) (by decide +kernel) v6b14Ok v6b29Ok
def j7 := hybridNode acts v6b30 db14 6
theorem chk7 {tab : MapTree PlanNode} (h : tab.all j7=true) : Consistent target raw 7 tab := hybridLevel (T:=target) (raw:=raw) (k:=6) (db:=db14) (acts:=acts) (prev:=v6b30) (tab:=tab) v6b30Ok db14Ok h
theorem br7 {v l r} (h : j7 v=true) (hl : Consistent target raw 7 l) (hr : Consistent target raw 7 r) : Consistent target raw 7 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=6) (db:=db14) (acts:=acts) (prev:=v6b30) v6b30Ok db14Ok h hl hr
def v7b0 := nd 11 0x6c6c2755a3c3985506f86e000 9 0xa1a929c6a9ab4b94e24c96834d1003b31ca81e75ce7d12c890309e81aae71ae492d28b6b2044431973ccbd0cac59120613ce349d6141127af7e77e4002c218a29e45cc65138890309eaba3671a7e9c2da25288b2d068b44010cc60a079d7b994cb2240c27a7e8d9c681a70b108224c2913088000004b31a8a1e716e6532c89026a8a71a1a96aee943432190494c2cc91a20012cc722e791721a44b2240c27a8ebca1a71b02943441034c0c941220000012cc0aae7bd739a44b90309a93a3e859c688a08d88949530b51a2400f4c6084f9d739944c2240c27a1a999c6a3a60b208a0894146880000047310ab9e754e74b2240c26 75 0x7f4d5feab762b6a9688fe9abfd4ce172a6bbd5fd357fa33959d2e592bfa6aff43cd22b3b7447f4d5fe878c57b6db71fe9abfd0df5b43026d5fd357fa196ec9c68dc7fa6aff420784e589447f4d5fe7193fe678371
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b0Ok : Consistent target raw 7 v7b0 := chk7 (tab:=v7b0) (by decide +kernel)
def v7b1 := nd 11 0xad7245dab0447464470000 8 0xa4e88cd27126712009122041b22b434898446185145e19a5bf38e65441a2a94a00d868901a9aaccd722b434898446144f49e696fd1138e626d8214da65808101b9a09c0f7ab734899186144f90dbf38d764aa5fee100809526bd316a1a48b2230e27cef4daae71c88b14e189a610202f374a81e776e84b2230c289f39a4f259c4917fcc80c13a5d4f22b63a711186144faad575dce24c2b0e5640809d36a79b5a1e2c88c30a27a4e9bcef39a2271cbcfd615126984080c4dd0e079d5b9d3088c30a27 76 0xfe8df5a1fe307cba9aafe8df5a1fd51a1b1693fe8df5a1f43e02539b1fe8df5a1d7f47801013fe8df5a1c1e935775b1fe8df5a1352899b9d73fe8df5a0dd0ba670513fe8df5a0a7c2c1b19b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b1Ok : Consistent target raw 7 v7b1 := chk7 (tab:=v7b1) (by decide +kernel)
def v7b2d := ne 0x271cef2fa23392e48c924800024a4912049374998e756e74c2230a26
def v7b2 := planBranch v7b2d v7b0 v7b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b2Ok : Consistent target raw 7 v7b2 := br7 (v:=v7b2d) (by decide +kernel) v7b0Ok v7b1Ok
def v7b3 := nd 11 0x67db07289e231e4e66e46f000 9 0x164625a818ad2271118614516fd27944e249a139fd8b205240000008000000001a9753c8ad8d2274618513d578267138e7b4fe947f58cc2514d0203234c281e756e6d32230c289e71ce33da7f4a2e48c9249492240001204934c8e9e716e6d32230a26b7e71a4c75056a2501f24cbade456c7112230c289eaba7f349c49991200a122040b23b434996446185145016964f38e4a5c44b48800f9aa5d7a22f63291c4461c4f51e69a453f5dce26a188c049b44a20363568e9e43686932c88c289eabcd33ea7e71aecd4c70a6d32c04080e4d08a079d5f9a4cb8c30a27 76 0xfe8df5a28b9654c2d6cfe8df5a281a3da5bd73fe8df5a244e0631b5b1fe8df5a24401881229afe8df5a23e285757d73fe8df5a236e436805aafe8df5a2369d4b392f3fe8df5a236055b77293fe8df5a22cf1bc195b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b3Ok : Consistent target raw 7 v7b3 := chk7 (tab:=v7b3) (by decide +kernel)
def v7b4 := nd 10 0xfb2f0a4de045cba17400 8 0x320c87239c7222c996d951a0400bcd52e0d156b9f48b2230e27b76abaee7124cb0fb15d240ac80000010000000003136a7995a1a58b8c30a273b52659481b2b18446185145b538e5f4612a2833954088953663995a1958c2230a27ce271b5e93cd8b64470a29a0405c699707ceadd02244618513ac8c4b50315c44e2230c28a04d48d61182ca2798446145026a46a09016533888c30a28 76 0xfe8df5a41fa98d29331fe8df5a41a58fad8513fe8df5a3f58e706f42afe8df5a3f4af9566113fe8df5a3d7b7db559b1fe8df5a3466cdff00e8fe8df5a2f65c16b9326fe8df5a2958d09b888a
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b4Ok : Consistent target raw 7 v7b4 := chk7 (tab:=v7b4) (by decide +kernel)
def v7b5d := ne 0x67b45e4b3892082bfe64088952ba7905b194ce2230a27
def v7b5 := planBranch v7b5d v7b3 v7b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b5Ok : Consistent target raw 7 v7b5 := br7 (v:=v7b5d) (by decide +kernel) v7b3Ok v7b4Ok
def v7b6d := ne 0x342d028ca2f3da2b2f9c5170b040589b4c1288104c0000000100000003502079d5b994cc2230a27
def v7b6 := planBranch v7b6d v7b2 v7b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b6Ok : Consistent target raw 7 v7b6 := br7 (v:=v7b6d) (by decide +kernel) v7b2Ok v7b5Ok
def v7b7 := nd 11 0x614a913adedae651270057800 9 0x149daf388e20401020000000000001000c0a814456c7d13888c30a28cee9fd36a39c4b4602594892480c4d523079cc3a14cb2230a27591896a062b2b1c446185145259fd3f914e25a308249b4c14406a60000000080000001a9503ce6dcfa659118513db55964b38920823ec5902420000004000000000d4fa96652c6563a30c289c4d28c81182ca89164461c519c51138e6d7816140180004480b8d526489d5ba044c2230a27a4ad7a23419c4b0848249a6094406c60000000080000001a9705ceadcfa261118513db538e955592a2339540789336a7995a1b5888c30a27 76 0xfe8df5a4d34b69eb08afe8df5a49723278c709fe8df5a482f448777ecfe8df5a47dba709f5b1fe8df5a47901ce107f3fe8df5a459b5bb4f6f0fe8df5a451b7b0dc64dfe8df5a44506b6d99b1fe8df5a43247a1da513
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b7Ok : Consistent target raw 7 v7b7 := chk7 (tab:=v7b7) (by decide +kernel)
def v7b8 := nd 10 0xef35faae4e7c53c37c00 8 0xb2312d40c571b4488c30a28591896a062b8d22446185145bf49ead389251ffd8b2046485753d8ad8e348c618513ac8c4b50315e74b2230c28a164625a818af345911861451a95575dce24ca3ec55640909076a7995e1e68b8c30a273b52651461b2ba659118514557914e23820401220000000000100000c0c81665687d62c88c30a28 76 0xfe8df5b03076ffc7426fe8df5afd3dc4d55d6cfe8df5afc9e9d2eed73fe8df5af8d76ca04482fe8df5ae72bf9c6e50cfe8df5ae68cd2207513fe8df5a70cb3f8edb82fe8df5a66c008a6782a
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b8Ok : Consistent target raw 7 v7b8 := chk7 (tab:=v7b8) (by decide +kernel)
def v7b9d := ne 0xb2312d40c57962c88c30a28
def v7b9 := planBranch v7b9d v7b7 v7b8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b9Ok : Consistent target raw 7 v7b9 := br7 (v:=v7b9d) (by decide +kernel) v7b7Ok v7b8Ok
def v7b10 := nd 11 0xbc3492393965687106f000 8 0x50d494e38360a5d951264345a68101d992580dbab73e89644a1c4f55ce386dc64f6e9adb68040b0893026d95a1958b2250e27a0271a4f0925a68a7a9021224bc9f456c65138894389e86bd271bc3012c8228225051a20000011cc12d269d5b9b44894389aabbeee69c69fb8cd3114aa30b51a2400f4c90906dddb994cb2250e27bba71a1aefb7efe3486090c94c2e191a04012cc92526d15a1a44b2250e27bc30ca1a71c4afe35103418c845220000011cc06d26dd5f9a44b94389a93baa71a22e72cb45250b2d068b44010cc90c07dd5b9944c2250e27 76 0xfe8e9d07e9438c69ee1fe8e9d0798ec6af6643fe8e9d0600374a79ea3fe8e9d05af8aa3dcbcafe8e9d05ab852c376e1fe8e9d05a18e7741bc3fe8e9d05979bfcdabcafe8e9d0572d17271ae1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b10Ok : Consistent target raw 7 v7b10 := chk7 (tab:=v7b10) (by decide +kernel)
def v7b11 := nd 11 0x854f35b82a63d84ec2e800 8 0x1da1300a305946ba888c30a00d28ce1182ca25d244a1c5026946709016512c89e50e28b56d6b6271b5cb265b68c681002f354b817772a7d1a888c309e81b46dc9c6da2e225a44007cd536a5dbca195aa2230c27b5abb9c6df254b7f7080404a9352e9e70d2351118613d0168da538d9d679ab09c8c00004902007e6a97528aa74ca5511186c4684c228c16512e82240c28 77 0xbf1e6bb822a3f428f56df7d815423ee2bd1b026fbce20abb6628ac5fc2fec0f9616bef368a8157f607cb08dcc0a8b7bbbfb03e57c90e885893ddfd81f2bd9e822fb14fcfeb4419eed42a25b460
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b11Ok : Consistent target raw 7 v7b11 := chk7 (tab:=v7b11) (by decide +kernel)
def v7b12d := ne 0x7684c229016512c89a40c28
def v7b12 := planBranch v7b12d v7b10 v7b11
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b12Ok : Consistent target raw 7 v7b12 := br7 (v:=v7b12d) (by decide +kernel) v7b10Ok v7b11Ok
def v7b13d := ne 0x1445d538d01739644220939026880000048325908e756e6513089626
def v7b13 := planBranch v7b13d v7b9 v7b12
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b13Ok : Consistent target raw 7 v7b13 := br7 (v:=v7b13d) (by decide +kernel) v7b9Ok v7b12Ok
def v7b14d := ne 0xb2312d40c56962c88c30a28
def v7b14 := planBranch v7b14d v7b6 v7b13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b14Ok : Consistent target raw 7 v7b14 := br7 (v:=v7b14d) (by decide +kernel) v7b6Ok v7b13Ok
def j8 := hybridNode acts v7b14 db14 7
theorem chk8 {tab : MapTree PlanNode} (h : tab.all j8=true) : Consistent target raw 8 tab := hybridLevel (T:=target) (raw:=raw) (k:=7) (db:=db14) (acts:=acts) (prev:=v7b14) (tab:=tab) v7b14Ok db14Ok h
theorem br8 {v l r} (h : j8 v=true) (hl : Consistent target raw 8 l) (hr : Consistent target raw 8 r) : Consistent target raw 8 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=7) (db:=db14) (acts:=acts) (prev:=v7b14) v7b14Ok db14Ok h hl hr
def v8b0 := nd 11 0x19beb0c516868c48d800 7 0x334b7e86aee712c06080c04910180a161b6982c825103b1aa4d4f22b434896446185146696fd0d38d765b2120d405949b0db6996000004080399a1dd4f7abf34897186144f49e814051138e5e68150a24d4a110a893899602040ca6a8707ceadcca261118614519750138d119796422814128492490db6c9688000240e66ab335ceadcca261118513da59050138e43409a5b6556d12492936612586c20080369aa5d7a6ad7329164461c4f51e77434e340e726904187500938d80000c02092d9440e26e9753cfadce9644618513d0b38d0d40d0459161049b2c34890ca64b61a8d0040000200c62ae79d739944b2240c27 76 0xfe8df5a1d1f052010aafe8df5a1c7fdd79a0b1fe8df5a1a3334d30fc8fe8df5a1a2547227cb1fe8df5a17cf74877631fe8df5a07b8296f80b17f4d5fe814b071f7988
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b0Ok : Consistent target raw 8 v8b0 := chk8 (tab:=v8b0) (by decide +kernel)
def v8b1 := nd 11 0x1802743dc60289888000 7 0x2d1b5671a06d6a00d4522d3a892496933092906800401b4d52ea5dfce9946a2230c27b9a71a1a80b8cb245849b0cb4812ca6192da8d00010001f4c92d26dd5b9944b2250e27a1ad7a4a71c88b029984a5022d14832d32c3050206b354b81e756e7d12c88c30a28b6aaba067124164185161f62ba320884a9b53ccad0cac59118614514052792ce24920810a109cffb164110952ea7915b1944e2230c28a2f0ce271a0286d28db0c106b01b3090824894d00000401c4d32eb79d5b9b4488c30a27aaf3dd0a9f9c68134ca85134a4cc6534a450c6102065354281e776e6532c88c30a28 76 0xfec0f95ec93cf1d8b15fe8e9d05469147b81e1fe8df5a419a567293c8fe8df5a3c94e45b5b2afe8df5a23099253938afe8df5a1dfec7e9c0b1fe8df5a1dbe706f6bc8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b1Ok : Consistent target raw 8 v8b1 := chk8 (tab:=v8b1) (by decide +kernel)
def v8b2d := ne 0x65d4fd0338e7a5cb60864c05b6db60001b6904936881d0d5a3a79cdb994cb2230a27
def v8b2 := planBranch v8b2d v8b0 v8b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b2Ok : Consistent target raw 8 v8b2 := br8 (v:=v8b2d) (by decide +kernel) v8b0Ok v8b1Ok
def j9 := hybridNode acts v8b2 db14 8
theorem chk9 {tab : MapTree PlanNode} (h : tab.all j9=true) : Consistent target raw 9 tab := hybridLevel (T:=target) (raw:=raw) (k:=8) (db:=db14) (acts:=acts) (prev:=v8b2) (tab:=tab) v8b2Ok db14Ok h
theorem br9 {v l r} (h : j9 v=true) (hl : Consistent target raw 9 l) (hr : Consistent target raw 9 r) : Consistent target raw 9 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=8) (db:=db14) (acts:=acts) (prev:=v8b2) v8b2Ok db14Ok h hl hr
def v9b0 := nd 1 0x0 1 0x65d434e340d005d94d841b48a09b6db44a4024e36c108001b0832402896ca20c2354ba9e756e6512c88c30a28 76 0xfe8df5a176f322776c8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b0Ok : Consistent target raw 9 v9b0 := chk9 (tab:=v9b0) (by decide +kernel)
def rootNode : PlanNode := ⟨[],ps 0x204422015,codes 10 0 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 10 := root_plan (T:=target) (raw:=raw) (k:=9) (db:=db14) (tab:=v9b0) (acts:=acts) v9b0Ok db14Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t4_4_4970

namespace t4_5_34959
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [32505887,992,31744,1015808,32539681,67650,135300,270600,541200]
def target : W := 32540815
def a0 : Anchor := ⟨[1,2,0,3,4,6,7,5,8,9,11,12,10,13,14,1,1,1,1,1,1,1,1,1,1],32538623,t3_5_1103.target,t3_5_1103.raw,[32505887,992,31744,2114,4228,32506913,8456,16912],8,t3_5_1103.lower⟩
def a1 : Anchor := ⟨[0,2,1,3,4,5,7,6,8,9,15,17,16,18,19,0,0,0,0,0,0,0,0,0,0],33522687,t3_5_1103.target,t3_5_1103.raw,[32505887,992,1015808,32538657,131204,65602,262408,524816],8,t3_5_1103.lower⟩
def a2 : Anchor := ⟨[0,1,3,4,10,11,13,14,15,16,18,19,0,0,0,0,0,0,0,0,0,0,0,0,0],33418267,t3_4_295.target,t3_4_295.raw,[32505883,27648,884736,32539649,67586,270344,540688],7,t3_4_295.lower⟩
def a3 : Anchor := ⟨[1,2,0,4,6,7,5,9,11,12,10,14,1,1,1,1,1,1,1,1,1,1,1,1,1],32530167,t3_4_295.target,t3_4_295.raw,[32505879,736,23552,2114,4228,32506913,16912],7,t3_4_295.lower⟩
def a4 : Anchor := ⟨[0,2,3,4,5,7,8,9,15,17,18,19,0,0,0,0,0,0,0,0,0,0,0,0,0],33457085,t3_4_295.target,t3_4_295.raw,[32505885,928,950272,32538657,131204,262408,524816],7,t3_4_295.lower⟩
def a5 : Anchor := ⟨[0,1,2,3,4,10,11,12,13,14,15,16,17,18,19,0,0,0,0,0,0,0,0,0,0],33553439,t3_5_1103.target,t3_5_1103.raw,[32505887,31744,1015808,32539649,67586,135172,270344,540688],8,t3_5_1103.lower⟩
def a6 : Anchor := ⟨[1,2,3,4,6,7,8,9,11,12,13,14,1,1,1,1,1,1,1,1,1,1,1,1,1],31710,t3_4_295.target,t3_4_295.raw,[30,960,30720,2114,4228,8456,16912],7,t3_4_295.lower⟩
def a7 : Anchor := ⟨[0,2,1,4,5,7,6,9,15,17,16,19,0,0,0,0,0,0,0,0,0,0,0,0,0],33260279,t3_4_295.target,t3_4_295.raw,[32505879,736,753664,32538657,131204,65602,524816],7,t3_4_295.lower⟩
def a8 : Anchor := ⟨[1,0,3,4,11,10,13,14,6,5,8,9,1,1,1,1,1,1,1,1,1,1,1,1,1],32534395,t3_4_23.target,t3_4_23.raw,[32505883,27648,864,2114,32506913,8456,16912],5,t3_4_23.lower⟩
def a9 : Anchor := ⟨[0,1,2,4,10,11,12,14,15,16,17,19,0,0,0,0,0,0,0,0,0,0,0,0,0],33283095,t3_4_295.target,t3_4_295.raw,[32505879,23552,753664,32539649,67586,135172,540688],7,t3_4_295.lower⟩
def a10 : Anchor := ⟨[2,0,3,4,7,5,8,9,12,10,13,14,2,2,2,2,2,2,2,2,2,2,2,2,2],32536509,t3_4_23.target,t3_4_23.raw,[32505885,928,29696,4228,32506913,8456,16912],5,t3_4_23.lower⟩
def a11 : Anchor := ⟨[0,1,3,4,15,16,18,19,5,6,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0],33391483,t3_4_23.target,t3_4_23.raw,[32505883,884736,864,32538657,65602,262408,524816],5,t3_4_23.lower⟩
def anchors : Array Anchor := #[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a0,a0,a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : anchorsPass target anchors 4=true := by decide +kernel
def pd := poolChunk target anchors 4
def pe := poolRead target anchors 4
def db0 := pd 0 29 31 0x1c510294c38414c20ca2a618650d11c708280000812851c20a628e105180010258618414a61c20a318630d10001024c000000230c20a4186105108328a88419454871c20a530e105218708288e38414251c20a418610500c308298000412a000209418610518000824800041220000000
theorem db0Ok : poolDBValid target db0 := packed_db_ok rootsOk 0 29 31 _
def db1 := pd 32 29 31 0x20a40619434a000a016000514b00028a4c618c34a0004095000000180000018000000a000c291000414a00020a44c38414a000a014000514a14708288a38414a000c195000000200028a480014024000a192000000114708280a38c34451c61a500030c918708280000c32a0004091
theorem db1Ok : poolDBValid target db1 := packed_db_ok rootsOk 32 29 31 _
def db2 := MapTree.node 31 (pe 0x4090).1 db0 db1
theorem db2Ok : poolDBValid target db2 := ⟨readPass rootsOk 0x4090,db0Ok,db1Ok⟩
def db3 := pd 64 40 31 0x41482a5000000a49a31260461b200051c61a931270461b5000000a396000704a2a000060461a20000006199000000a39400070461a5000614c2a000041482a700041482a4000000a19800051c61a700051c61a100051c61a4000000619700071ca1a0000000a19300000061910000006194000000a2900000004092000000c29000030cc1a5000000829600051c61a600051c61a300051c61a0
theorem db3Ok : poolDBValid target db3 := packed_db_ok rootsOk 64 40 31 _
def db4 := pd 96 40 30 0xc29500060482a400070482a1000000a496000704a2a5000000a295000000829700061cc1a50000000007000614c2a500071ca1a500070482a000060482a6000704a1a5000000a19b00041482a000041482a3000000a494000000a49b40651c61b031260461b638651c61b6000000000b00041482a6000000a19538641482b200041482a940641482b540251c61b500041482a2
theorem db4Ok : poolDBValid target db4 := packed_db_ok rootsOk 96 40 30 _
def db5 := MapTree.node 95 (pe 0xa).1 db3 db4
theorem db5Ok : poolDBValid target db5 := ⟨readPass rootsOk 0xa,db3Ok,db4Ok⟩
def db6 := MapTree.node 63 (pe 0x8293).1 db2 db5
theorem db6Ok : poolDBValid target db6 := ⟨readPass rootsOk 0x8293,db2Ok,db5Ok⟩
def pairsData : List (Row × Row) := [(0,4),(0,5),(0,10),(1,4),(1,6),(1,16),(2,4),(2,12),(2,17),(3,4),(3,8),(3,13),(3,18),(7,5),(7,6),(7,8),(7,10),(7,12),(7,13),(7,16),(7,17),(7,18),(11,5),(11,6),(11,8),(11,10),(11,12),(11,13),(11,16),(11,17),(11,18),(15,5),(15,6),(15,8),(15,10),(15,12),(15,13),(15,16),(15,17),(15,18)]
def ps := decodePairs pairsData
def action0 : Action target raw := ⟨[0,2,1,3,4,10,12,11,13,14,5,7,6,8,9,15,17,16,18,19,20,21,22,23,24],[⟨64,false,6⟩,⟨800,false,5⟩,⟨128,false,4⟩,⟨65538,false,1⟩,⟨33325081,true,0⟩,⟨131076,true,1⟩,⟨2048,true,4⟩,⟨25600,true,5⟩,⟨4096,true,6⟩],by decide +kernel,by decide +kernel⟩
def acts : List (Action target raw) := [action0]
def words : Array W := #[992,31744,67650,68578,135300,162948,270600,294152,338922,425356,1015808,1017922,1020036,1024264,1026378,1028492,1030606,32505887,32506879,32537631,32539681,32540641,32540671,32570401,32570431,32574463,32668831,32832809,32964013,33521695,33523807,33525919]
def nd := structPlanChunk words ps 5 40 10
def ne := structPlanRead words ps 5 40 10
theorem prev0Ok : Consistent target raw 0 .nil := trivial
def v1 : MapTree PlanNode := .nil
theorem v1Ok : Consistent target raw 1 v1 := trivial
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def j5 := hybridNode acts v4 db6 4
theorem chk5 {tab : MapTree PlanNode} (h : tab.all j5=true) : Consistent target raw 5 tab := hybridLevel (T:=target) (raw:=raw) (k:=4) (db:=db6) (acts:=acts) (prev:=v4) (tab:=tab) v4Ok db6Ok h
theorem br5 {v l r} (h : j5 v=true) (hl : Consistent target raw 5 l) (hr : Consistent target raw 5 r) : Consistent target raw 5 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=4) (db:=db6) (acts:=acts) (prev:=v4) v4Ok db6Ok h hl hr
def v5b0 := nd 10 0xa8e58835c25dd2c3849612c00 10 0x9378ca1282be12e08b118719443057b260116229e788020a93a1524c520de801036e8a2a4988a78e20082a4e8748b10af1a00105a5c8e9162196340460b0e2b562c453cec00817b0549c988578cc0102e592f28b11cf19802060b25c116 77 0x2c59bd94c1a413f9a437615c8072027b53d85b3afa06849025c663bed5d7d0319304ec42e38faebe7c2ca45adbdc6c0175e38bc0a94d251f1acbaeef172a611fb6786f5d775b3d2c5dfc9bf8c1ebba84f60f2904f1a15ae972289f7e5c0e29b08
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b0Ok : Consistent target raw 5 v5b0 := chk5 (tab:=v5b0) (by decide +kernel)
def v5b1 := nd 10 0x258835c25dd2c3849612c00 9 0x188f5942517bb20af26219e3284a0af64bca2cc23ce51147eec82c018c47ad0128bd39056ab1227598430dde252606244e330860bbc4b822c620d680945fb0e2a4989058d81103f61c558b120b3a82207a928a926 77 0x1e0fe9fa99de8c25e0fceadf36a5503abcfb07e5b272cb43ffba71016ced23cbf717ace2691bd7691a71e495bebf4408bb48be660ca72097f845da32ff393e0d43eb0faed197cf8ce685c15b2d768bec35ad63754d3b07
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b1Ok : Consistent target raw 5 v5b1 := chk5 (tab:=v5b1) (by decide +kernel)
def v5b2d := ne 0x122b1c04307a828e916
def v5b2 := planBranch v5b2d v5b0 v5b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b2Ok : Consistent target raw 5 v5b2 := br5 (v:=v5b2d) (by decide +kernel) v5b0Ok v5b1Ok
def j6 := hybridNode acts v5b2 db6 5
theorem chk6 {tab : MapTree PlanNode} (h : tab.all j6=true) : Consistent target raw 6 tab := hybridLevel (T:=target) (raw:=raw) (k:=5) (db:=db6) (acts:=acts) (prev:=v5b2) (tab:=tab) v5b2Ok db6Ok h
theorem br6 {v l r} (h : j6 v=true) (hl : Consistent target raw 6 l) (hr : Consistent target raw 6 r) : Consistent target raw 6 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=5) (db:=db6) (acts:=acts) (prev:=v5b2) v5b2Ok db6Ok h hl hr
def v6b0 := nd 11 0x2ac4c987eeed9ba8939c5f863000 10 0xac2af9c672272010421009262c53964a4c1179c694a94712020244c00e92e05b2cc4bca2d54d51388e40082221109410d94928a928bd514e4e23c80392825a2b996cc38a928b55546ce23c80391922a4f996cd28a928b5b36fdc9584e25946922003a640089262d33964b822d6859f66ce35d974908d189a4405e6201682e27f30e2ac548a78d80183060a81045eecbaee89c6b09c8dd71b688074cc9300044ee520a3a45ac19caef9c6afb08d6960002c6880181992084a89fcd28e915 77 0x2bba82525cd03db533c95dd33bf590c00a0f9ebaebf47cc57c3397988f575fa1872812bb2237aebafd08b8f7951a23bd6e97225a4b6e3ac6188c748f9499764a9443909ba475c61f2a4d631147dd2390a36838967e1758e91c825175bc19ccef3
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b0Ok : Consistent target raw 6 v6b0 := chk6 (tab:=v6b0) (by decide +kernel)
def v6b1 := nd 10 0x36cc72cc9f22c7718c2e400 9 0x5b36edb95e4e2589a491001e3404309316d17b25c116229e788020a8da28a927229e388040a93a150117229e368040b745150117230e028880acc4c5c117215e180020a8c5c8e9172196340460a8e415ab179c686a228326c201840001000000000001a09e08e0df30c2a4e4d455162a80610000800000000000b04700776f9a4152726 77 0x1615c6b3ede10feca8dbafa0626b5a218292d0157cf85945c45f993db8abe7c181700204acba455e82520809c829548a2af1c5d4a9ab225c487157778afda5ad8c5a100abbabc42727ccb0c93d75dd5e12ac7cb23449eb
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b1Ok : Consistent target raw 6 v6b1 := chk6 (tab:=v6b1) (by decide +kernel)
def v6b2d := ne 0x229e360060bd82a4c117
def v6b2 := planBranch v6b2d v6b0 v6b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b2Ok : Consistent target raw 6 v6b2 := br6 (v:=v6b2d) (by decide +kernel) v6b0Ok v6b1Ok
def v6b3 := nd 11 0x25cbe772ed1d471bd2703a028000 10 0x489c2610c1f2cc4b822f484e34a52649c805900004000000000007203a0b85edd3105793120b1b02405ff150208b920b1b02307ec38a808bd374e0b201840002000000000003c00d01eef6e9c82a49a71a4298a5c9ca01440001000000000001e40a81e17b74c51524d4dd77388e9008212c34179b4ba720ab162416388460f5251501179ca71b06c227801011272450150b4ba628e9162416328460ab8415c117 77 0x2d22f968bf74ccaadc4569136e548e3352779ebb464a173bbcd48d8b715a3250a919250a60f48ad17d6f0136e525c1bd768beb6a9430d6889debb45f51310b4031f11b5da2f024690a59baad0fad177f8d2d785149009762cdeb42e3e30654832
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b3Ok : Consistent target raw 6 v6b3 := chk6 (tab:=v6b3) (by decide +kernel)
def v6b4 := nd 10 0x2f88c1e0641403c0a014000 9 0x2bcaee711c801040082526368776415c117a1a90a3c7200c40001000000000001809a92e04974c41527277402f22c62f4c415e5178486122ca3f4e4152517844e122c83f4c51525172196328460ab6415e51754ce023cc3b0c2a4e51754c6023cc3b482a4e517611e7288c4f4c4162e07 77 0x1e0fbe5690a47dc35a33eebaada15ee8c9dfda1f75cad87ef3db9dead0fba3bfe97946c4fc7e87dd1dfe7471d0fd8cf43eadf35f3bb9bf03eb89f48d4a77b0aa7b59ed0fa46a51ebed1d708f68769c28467073b71bc8a2
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b4Ok : Consistent target raw 6 v6b4 := chk6 (tab:=v6b4) (by decide +kernel)
def v6b5d := ne 0x244eb30861f966252607
def v6b5 := planBranch v6b5d v6b3 v6b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b5Ok : Consistent target raw 6 v6b5 := br6 (v:=v6b5d) (by decide +kernel) v6b3Ok v6b4Ok
def v6b6d := ne 0x230e328880ab64160117
def v6b6 := planBranch v6b6d v6b2 v6b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b6Ok : Consistent target raw 6 v6b6 := br6 (v:=v6b6d) (by decide +kernel) v6b2Ok v6b5Ok
def j7 := hybridNode acts v6b6 db6 6
theorem chk7 {tab : MapTree PlanNode} (h : tab.all j7=true) : Consistent target raw 7 tab := hybridLevel (T:=target) (raw:=raw) (k:=6) (db:=db6) (acts:=acts) (prev:=v6b6) (tab:=tab) v6b6Ok db6Ok h
theorem br7 {v l r} (h : j7 v=true) (hl : Consistent target raw 7 l) (hr : Consistent target raw 7 r) : Consistent target raw 7 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=6) (db:=db6) (acts:=acts) (prev:=v6b6) v6b6Ok db6Ok h hl hr
def v7b0 := nd 12 0x91986e79f6f362f54146938d2b11cf0ed000 12 0x2969ca92aceb19c4d5692649a634400d4d403d55c19a618549822f4b55f474e44cd5b27200f918a7a4bab34d20a93045eaba5a71a4aae9c8d99524418d1002f370d7497066966252608bd094e4e3541213a03a50202726b49732d94720a928bd3153d094bce25901230b440202e3725d49f02d94628a928bce56fd755b54b389b04951824b349223648440a66c08e92e0db2cc4b822d66551644e35d972d849010340a8da4408e6255682e2ff28e41562d7e5f57cd5338ce46b64b6c6db7184480f0c502d15047e7b0540822f78dd9395e154ce26b6496d49289a0400f0cc94423047e524a2a022f7bd675dd51389636ca4912494402e36910289a805e2b89fcc38a808b57f57d87554e258d96924492c82a02da440a26668a11e27f34a2a022d395cf38d5760d84692c9a4b5092002c9b1a20523724d09503f94628e916 77 0xaee993e98022b91e1915774c9ba8d0a8f470c8abba64daffbf3a0586455d7e83be74c1b100402aebf41738e2e4354a013a5c4e7a7396e3b90729d23e4da98217d9fd054e91d70099e2ba8184fd748e46c67690fbe3c7eba47210437799c575729d23904a172cc23ccb94e91c80dc164e136450a
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b0Ok : Consistent target raw 7 v7b0 := chk7 (tab:=v7b0) (by decide +kernel)
def v7b1 := nd 11 0x1cbb205318c5035b12943845b48c000 11 0x14b533494e44e0100e20000800000000000d04d497024ba620a93046272a12829c6832cc68804cc0002000000000003403525c09251882a4e518a4a99a5a8f9c8b0b6946a10590880e4c0002000000000003c11d25c3dae9882a4c0f5b4e54cd7549ce268b74230b4080179b223b4b85a5d31057045c9058981203f61854082314cd774dce24bd53c9200f93921e4bcda5d39054045e99afec3af6712e2449226105a200706e48a15e16974c5150117aeed5b5ebc9c4b228c392289340801e1a2219498be8ad9057045c8a78a20102a368a2a0230461c05114151882c5c1189c672a1a83a0a8434a234a1026884407060001000000000001e49e10e0df28c4152727 77 0x775ca8408a8c2b65d1eba46a4f012e4163be2b569135936fb6d1894322b4885a09fd4936279915a325059685024694ce6d177fa800fa35970e4568bbfc68af6c8261722b0ae34edda69b2a8f7957cf82a5882887bf4ce6bd04a149c1151fb7d735dd5dfb5685d1cdc002
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b1Ok : Consistent target raw 7 v7b1 := chk7 (tab:=v7b1) (by decide +kernel)
def v7b2d := ne 0x1424e34a5464a3db206d204a4d88e92e05b28c415e517
def v7b2 := planBranch v7b2d v7b0 v7b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b2Ok : Consistent target raw 7 v7b2 := br7 (v:=v7b2d) (by decide +kernel) v7b0Ok v7b1Ok
def j8 := hybridNode acts v7b2 db6 7
theorem chk8 {tab : MapTree PlanNode} (h : tab.all j8=true) : Consistent target raw 8 tab := hybridLevel (T:=target) (raw:=raw) (k:=7) (db:=db6) (acts:=acts) (prev:=v7b2) (tab:=tab) v7b2Ok db6Ok h
theorem br8 {v l r} (h : j8 v=true) (hl : Consistent target raw 8 l) (hr : Consistent target raw 8 r) : Consistent target raw 8 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=7) (db:=db6) (acts:=acts) (prev:=v7b2) v7b2Ok db6Ok h hl hr
def v8b0 := nd 11 0x1a16b945466c88089800 7 0x15bd6d4cce3634e46a4b72495a2d38d520b2211634880379b927a4b85a5d31054082314b4e549557414e26d86416827594936614653180d1006e3724f49706694620a93046272aeaabadaa39c4d2490c8c466480b7243492cc1212d8440fc6d88ed2e0fb28c415c117adeb6ace71a9e72354db3246dd69b70925930868dadc8d103f1ab07aab81fcc30a81045eb7adaaf9c6aa9c8d2d990b64b4db8492c830ca4b723440ec6769e92e2ff3482a04117adeabaeea89c4b144129b65248a2492ca2107096d220773726bc9717f94720a808bd575fd8753ce25db0d871c31b6946c926104b0d8323440fa6e4ba15e07f28c5150117 77 0x5a2eff00511f853674e6bba64ae9a9786d67272e9713886a51df56b7e1748e41690d496cbf5f0ba47207a539de917af85d239036564ba6ba97c2e91c80db59f80b7dbe1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b0Ok : Consistent target raw 8 v8b0 := chk8 (tab:=v8b0) (by decide +kernel)
def j9 := hybridNode acts v8b0 db6 8
theorem chk9 {tab : MapTree PlanNode} (h : tab.all j9=true) : Consistent target raw 9 tab := hybridLevel (T:=target) (raw:=raw) (k:=8) (db:=db6) (acts:=acts) (prev:=v8b0) (tab:=tab) v8b0Ok db6Ok h
theorem br9 {v l r} (h : j9 v=true) (hl : Consistent target raw 9 l) (hr : Consistent target raw 9 r) : Consistent target raw 9 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=8) (db:=db6) (acts:=acts) (prev:=v8b0) v8b0Ok db6Ok h hl hr
def v9b0 := nd 1 0x0 1 0x15bd6d55ce353ce46b68b4aa6d62b36d85db5a25a6dc6ada41259061068b496ec688330dc93d25c1fe51882a04118 76 0xe91c8073ef099df61f8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b0Ok : Consistent target raw 9 v9b0 := chk9 (tab:=v9b0) (by decide +kernel)
def rootNode : PlanNode := ⟨[],ps 0x8082024b,codes 10 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 10 := root_plan (T:=target) (raw:=raw) (k:=9) (db:=db6) (tab:=v9b0) (acts:=acts) v9b0Ok db6Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t4_5_34959

namespace t3_4_301
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33550351,240,3840,33550609,546,1092,2184]
def target : W := 33550637
def a0 : Anchor := ⟨[0,1,2,4,5,6,8,9,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33552247,t3_3_85.target,t3_3_85.raw,[33550343,112,1792,33550609,546,1092],6,t3_3_85.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : anchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,1),(0,4),(2,1),(3,1),(5,1),(5,4),(8,4)]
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
def rootNode : PlanNode := ⟨[],ps 0x7f,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 7 := root_plan (T:=target) (raw:=raw) (k:=6) (db:=db0) (tab:=v6) (acts:=acts) v6Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t3_4_301

namespace t4_5_35223
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [32505887,992,31744,1015808,32539681,67650,135300,270600,541200]
def target : W := 32541079
def a0 : Anchor := ⟨[0,1,2,4,3,10,11,12,14,13,15,16,17,19,18,0,0,0,0,0,0,0,0,0,0],33553439,t3_5_1103.target,t3_5_1103.raw,[32505887,31744,1015808,32539649,67586,135172,540688,270344],8,t3_5_1103.lower⟩
def a1 : Anchor := ⟨[0,2,3,1,4,5,7,8,6,9,15,17,18,16,19,0,0,0,0,0,0,0,0,0,0],33522687,t3_5_1243.target,t3_5_1243.raw,[32505887,992,1015808,32538657,131204,262408,65602,524816],9,t3_5_1243.lower⟩
def a2 : Anchor := ⟨[0,2,3,4,5,7,8,9,15,17,18,19,0,0,0,0,0,0,0,0,0,0,0,0,0],33457085,t3_4_363.target,t3_4_363.raw,[32505885,928,950272,32538657,131204,262408,524816],8,t3_4_363.lower⟩
def a3 : Anchor := ⟨[1,2,3,0,6,7,8,5,11,12,13,10,1,1,1,1,1,1,1,1,1,1,1,1,1],32521711,t3_4_363.target,t3_4_363.raw,[32505871,480,15360,2114,4228,8456,32506913],8,t3_4_363.lower⟩
def a4 : Anchor := ⟨[1,2,3,0,4,6,7,8,5,9,11,12,13,10,14,1,1,1,1,1,1,1,1,1,1],32538623,t3_5_1243.target,t3_5_1243.raw,[32505887,992,31744,2114,4228,8456,32506913,16912],9,t3_5_1243.lower⟩
def a5 : Anchor := ⟨[0,1,4,3,10,11,14,13,15,16,19,18,0,0,0,0,0,0,0,0,0,0,0,0,0],33418267,t3_4_295.target,t3_4_295.raw,[32505883,27648,884736,32539649,67586,540688,270344],7,t3_4_295.lower⟩
def a6 : Anchor := ⟨[1,2,3,4,6,7,8,9,11,12,13,14,1,1,1,1,1,1,1,1,1,1,1,1,1],31710,t3_4_363.target,t3_4_363.raw,[30,960,30720,2114,4228,8456,16912],8,t3_4_363.lower⟩
def a7 : Anchor := ⟨[0,2,3,1,5,7,8,6,15,17,18,16,0,0,0,0,0,0,0,0,0,0,0,0,0],32997871,t3_4_363.target,t3_4_363.raw,[32505871,480,491520,32538657,131204,262408,65602],8,t3_4_363.lower⟩
def a8 : Anchor := ⟨[5,7,8,0,2,3,15,17,18,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],32932269,t3_3_94.target,t3_3_94.raw,[416,32505869,425984,32538657,131204,262408],7,t3_3_94.lower⟩
def a9 : Anchor := ⟨[7,6,8,2,1,3,17,16,18,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],459214,t3_3_29.target,t3_3_29.raw,[448,14,458752,131204,65602,262408],5,t3_3_29.lower⟩
def a10 : Anchor := ⟨[1,3,0,4,6,8,5,9,11,13,10,14,1,1,1,1,1,1,1,1,1,1,1,1,1],32534395,t3_4_301.target,t3_4_301.raw,[32505883,864,27648,2114,8456,32506913,16912],7,t3_4_301.lower⟩
def a11 : Anchor := ⟨[1,2,4,3,11,12,14,13,16,17,19,18,1,1,1,1,1,1,1,1,1,1,1,1,1],1013790,t3_4_23.target,t3_4_23.raw,[30,30720,983040,67586,135172,540688,270344],5,t3_4_23.lower⟩
def a12 : Anchor := ⟨[1,3,0,6,8,5,11,13,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],32517483,t3_3_85.target,t3_3_85.raw,[32505867,352,11264,2114,8456,32506913],6,t3_3_85.lower⟩
def a13 : Anchor := ⟨[1,2,3,11,12,13,16,17,18,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],473102,t3_3_11.target,t3_3_11.raw,[14,14336,458752,67586,135172,270344],4,t3_3_11.lower⟩
def a14 : Anchor := ⟨[0,3,1,5,8,6,15,18,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],32866667,t3_3_85.target,t3_3_85.raw,[32505867,352,360448,32538657,262408,65602],6,t3_3_85.lower⟩
def a15 : Anchor := ⟨[0,2,4,3,15,17,19,18,10,12,14,13,0,0,0,0,0,0,0,0,0,0,0,0,0],33485853,t3_4_23.target,t3_4_23.raw,[32505885,950272,29696,32539649,135172,540688,270344],5,t3_4_23.lower⟩
def a16 : Anchor := ⟨[0,2,3,15,17,18,10,12,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],32945165,t3_3_11.target,t3_3_11.raw,[32505869,425984,13312,32539649,135172,270344],4,t3_3_11.lower⟩
def a17 : Anchor := ⟨[7,5,8,2,0,3,12,10,13,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],32519597,t3_3_29.target,t3_3_29.raw,[416,32505869,13312,4228,32506913,8456],5,t3_3_29.lower⟩
def a18 : Anchor := ⟨[0,1,2,3,10,11,12,13,15,16,17,18,0,0,0,0,0,0,0,0,0,0,0,0,0],33012751,t3_4_295.target,t3_4_295.raw,[32505871,15360,491520,32539649,67586,135172,270344],7,t3_4_295.lower⟩
def a19 : Anchor := ⟨[6,7,8,1,2,3,11,12,13,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6],14798,t3_3_94.target,t3_3_94.raw,[448,14,14336,2114,4228,8456],7,t3_3_94.lower⟩
def a20 : Anchor := ⟨[1,4,3,11,14,13,16,19,18,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],878618,t3_3_11.target,t3_3_11.raw,[26,26624,851968,67586,540688,270344],4,t3_3_11.lower⟩
def a21 : Anchor := ⟨[0,3,1,4,5,8,6,9,15,18,16,19,0,0,0,0,0,0,0,0,0,0,0,0,0],33391483,t3_4_301.target,t3_4_301.raw,[32505883,864,884736,32538657,262408,65602,524816],7,t3_4_301.lower⟩
def a22 : Anchor := ⟨[0,4,3,15,19,18,10,14,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33350681,t3_3_11.target,t3_3_11.raw,[32505881,819200,25600,32539649,540688,270344],4,t3_3_11.lower⟩
def a23 : Anchor := ⟨[2,3,0,4,7,8,5,9,12,13,10,14,2,2,2,2,2,2,2,2,2,2,2,2,2],32536509,t3_4_61.target,t3_4_61.raw,[32505885,928,29696,4228,8456,32506913,16912],6,t3_4_61.lower⟩
def anchors : Array Anchor := #[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a0,a0,a0,a0,a0,a0,a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : anchorsPass target anchors 5=true := by decide +kernel
def pd := poolChunk target anchors 5
def pe := poolRead target anchors 5
def db0 := pd 0 41 28 0xa090800306205100018310286000c19834238a30cc1b300040a50504001c52828491cc18816400020ca2a280038e10500e2905102c8714828816638a41440b180038a505040000028244000c18814640e30ca0b20001861051480983186c4624c18c36200000020929c538a20590e29c5102c6000829414100060c61a10000000000400000082400000000000
theorem db0Ok : poolDBValid target db0 := packed_db_ok rootsOk 0 41 28 _
def db1 := pd 29 41 28 0x619080000020484000c32828e000c18814100030ca0a1000000204900020510282000e28814600030cc1a300018660d080020510288000000812200041440a300020a2050c82983306ce000000812600020c40a000038a2050c000c318684000000812300060cc2a100038e50508000c328288000609414200030c20a000028e505080018708280000a384145
theorem db1Ok : poolDBValid target db1 := packed_db_ok rootsOk 29 41 28 _
def db2 := MapTree.node 28 (pe 0xa384140).1 db0 db1
theorem db2Ok : poolDBValid target db2 := ⟨readPass rootsOk 0xa384140,db0Ok,db1Ok⟩
def db3 := pd 58 30 28 0x18001c52100051488001452100041488001052140e50504a39414728e50504001412700000024001c32130e10514001852200060088001832238e50908001402838a50908001422230660d1c000000220a20510c38c34230e30d04a38c34228e30d04000c322
theorem db3Ok : poolDBValid target db3 := packed_db_ok rootsOk 58 30 28 _
def db4 := pd 87 41 27 0x30660d04000002824c000e294144000000409010320a50584000001024a404c18c36100050ca1a500000000034001851829090cc198364482714a0b200030a4053101983186c4000001472548660c61b080028650d300000000016000c19834400060cc1a190338a5059080983186ce404c19836320260cc1b2000000000140018318682000000000a
theorem db4Ok : poolDBValid target db4 := packed_db_ok rootsOk 87 41 27 _
def db5 := MapTree.node 86 (pe 0x4).1 db3 db4
theorem db5Ok : poolDBValid target db5 := ⟨readPass rootsOk 0x4,db3Ok,db4Ok⟩
def db6 := MapTree.node 57 (pe 0xe288144).1 db2 db5
theorem db6Ok : poolDBValid target db6 := ⟨readPass rootsOk 0xe288144,db2Ok,db5Ok⟩
def db7 := pd 115 41 28 0x40e304a0b110130660d88819c5282c491c609416420260cc1b300000050cc4001c52828c40ce29416120260cc1b080028630d2921983186c8714e08c36640660c61b30000005249521983306c2904e29416100060c61a180020a50510001831868c000c18c344206414a0b210130660d9c80983186c6000000001000061480a70000000003c001432869c404c18c364
theorem db7Ok : poolDBValid target db7 := packed_db_ok rootsOk 115 41 28 _
def db8 := pd 144 41 27 0x3066150c000c318680415029416148e60c40b090530660d88829c5282c2714a38c36338a51c61b310530660d8482983186c4000e28814000030ca1a290530630d84000c128282000001012a000304a0a380018250510000c1282860006094146000000a0920000005048c001833868840d0294161000000000900038a40528001833068c0010294144
theorem db8Ok : poolDBValid target db8 := packed_db_ok rootsOk 144 41 27 _
def db9 := MapTree.node 143 (pe 0xc19c341).1 db7 db8
theorem db9Ok : poolDBValid target db9 := ⟨readPass rootsOk 0xc19c341,db7Ok,db8Ok⟩
def db10 := pd 172 41 28 0x51c61a02473066159000000186400000014224492714a0b0800000514940000030a40924c19836100060cc0211c528e30d90000002804a000e294246000000a01980030660118000002844c924e29416431260c61b080000050c94001c72848c924c198364000000c19000030661518001c72828c000619834000060c82a180030641518000c3286800006194141
theorem db10Ok : poolDBValid target db10 := packed_db_ok rootsOk 172 41 28 _
def db11 := pd 201 41 27 0x18660d04000003004c0000018326000000c29300000060c8c000c3186820000000003000000a29000000041494001c728282000c19c54400061cc1a000040e509100020728288000e39434000051ca0a200028e509100018320a88000001432000071ca0a200000030c94001471868a000e39424400060cc2a20000005088c0000020a408250294161
theorem db11Ok : poolDBValid target db11 := packed_db_ok rootsOk 201 41 27 _
def db12 := MapTree.node 200 (pe 0xe394243).1 db10 db11
theorem db12Ok : poolDBValid target db12 := ⟨readPass rootsOk 0xe394243,db10Ok,db11Ok⟩
def db13 := MapTree.node 171 (pe 0x618c345).1 db9 db12
theorem db13Ok : poolDBValid target db13 := ⟨readPass rootsOk 0x618c345,db9Ok,db12Ok⟩
def db14 := MapTree.node 114 (pe 0x404c18c366).1 db6 db13
theorem db14Ok : poolDBValid target db14 := ⟨readPass rootsOk 0x404c18c366,db6Ok,db13Ok⟩
def db15 := pd 229 30 28 0x50cac829054228e30d1c000c32740e60d10e39434a00060c90001432a0007149000145260005148c001452400041498001052300041490001852300000044001c32418670d04000c32630e30d18c38c34330e30d10c28814028e30d18a38c34328e30d10000c323
theorem db15Ok : poolDBValid target db15 := packed_db_ok rootsOk 229 30 28 _
def db16 := pd 258 63 27 0x1cb08231195638c108061c61d0800000724e08c362000000e4a01186c20000000028e3052000000000704a1a5000000624e08c3620000000018730e800000018940230d840000000000060940000000010098344000000001c1186840000000040230d0400000000000c390000000000e29c5440000000010528a8e0000000020a5150800000000418a1a2800000100c38c362000000001851888a0000000000040cd0001c108061c61c1000000204831436500030420187187040000000030e30d1c0000000041482a380000070c8290567
theorem db16Ok : poolDBValid target db16 := packed_db_ok rootsOk 258 63 27 _
def db17 := MapTree.node 257 (pe 0x70c8290562).1 db15 db16
theorem db17Ok : poolDBValid target db17 := ⟨readPass rootsOk 0x70c8290562,db15Ok,db16Ok⟩
def db18 := pd 286 63 28 0x1c5284860000008130060d8c0000040e104a131800000000208c44500030420187187020000000020a515040000028e70482b100000080c8290562000000a3a0120ac20000024320a4158400000000704a2a0000000904a38c361000814a39c120b0400000000000524ac0020528e80482c0800506704a38c381000000e0947186c4000001c320a415840000038251c61b0800000000c5983430000000010520a820000000030e305200000008061c60b4000382100c38c1880000000000000028b1ce084030e30e8400000000624622280050a100c38c381
theorem db18Ok : poolDBValid target db18 := packed_db_ok rootsOk 286 63 28 _
def db19 := pd 315 52 27 0x819055300080c8290566000000001432f00070c829056400070c8290563000000001492f506704a38c38400070c8190573000704a38c364000704a38c36600070c8290566000704a38c363000000a38c34a000625008c364000000e594340000000e09435500090ca38c364000624e08c36600080ca38c36600000000143350000008290546000000000c32a0000000018321000000c018343382100c38c381000604c018363000000000c425
theorem db19Ok : poolDBValid target db19 := packed_db_ok rootsOk 315 52 27 _
def db20 := MapTree.node 314 (pe 0x100c38c361).1 db18 db19
theorem db20Ok : poolDBValid target db20 := ⟨readPass rootsOk 0x100c38c361,db18Ok,db19Ok⟩
def db21 := MapTree.node 285 (pe 0x202100c38c188).1 db17 db20
theorem db21Ok : poolDBValid target db21 := ⟨readPass rootsOk 0x202100c38c188,db17Ok,db20Ok⟩
def db22 := pd 343 63 28 0xa142018718708000401c938230e180000000062c8122800000100c38c36400000020187186cc000000000004089400000000000819b000000000000001658e7042018718748804401c938230e98001c108061c61c2000382100c38c38600070420187187060000004030e30d8c00000102510a2b28000000002090245000000e6841204cab1c6084030e30e908088039270461d3000182100c38c384000304201871870c0006084030e30e0c00000000414a2a3000000000e3943550000000010520a880000000020a4150c0000048641482b2000000000e094340
theorem db22Ok : poolDBValid target db22 := packed_db_ok rootsOk 343 63 28 _
def db23 := pd 372 41 27 0x614900000028a54000001053200071ce1a080038e70d100010520aa4000829054000041482a280000060cdc00147186a4000000c332000814c2a200038a515280000030654000e29c54100081cc1a080040230d10001c11868c0010098341000000c49000020a515100010528a86725008c36448661c61b21c938230d9901987186cc000a214545
theorem db23Ok : poolDBValid target db23 := packed_db_ok rootsOk 372 41 27 _
def db24 := MapTree.node 371 (pe 0xc390245).1 db22 db23
theorem db24Ok : poolDBValid target db24 := ⟨readPass rootsOk 0xc390245,db22Ok,db23Ok⟩
def db25 := pd 400 41 28 0x70482a3000000624880018b30a84000e394942000000000a800316625092198120ac8000c090553000000a19900030260d00001cb29284000c09054400060482a3000000524880018120a86000001052a38641482b29c128e30d950190520ac0804a38c360000000000b80000062cdcc4981186ca624e08c360000000c39300040261510001811868a0000018722
theorem db25Ok : poolDBValid target db25 := packed_db_ok rootsOk 400 41 28 _
def db26 := pd 429 41 27 0x40241504000003124c70ce09056200062cc4a31c3402415852198120ac2000e59494600060482a0800000524980000029246000c090545000804c2a0800382415000000030a42000001452700060482a3800302415080018b30a8c000e29454000000082938000000001c0000030a54000e09054200061cc4a30003965151800187312840010090544
theorem db26Ok : poolDBValid target db26 := packed_db_ok rootsOk 429 41 27 _
def db27 := MapTree.node 428 (pe 0x10533).1 db25 db26
theorem db27Ok : poolDBValid target db27 := ⟨readPass rootsOk 0x10533,db25Ok,db26Ok⟩
def db28 := MapTree.node 399 (pe 0xe08c340).1 db24 db27
theorem db28Ok : poolDBValid target db28 := ⟨readPass rootsOk 0xe08c340,db24Ok,db27Ok⟩
def db29 := MapTree.node 342 (pe 0x904a38c364).1 db21 db28
theorem db29Ok : poolDBValid target db29 := ⟨readPass rootsOk 0x904a38c364,db21Ok,db28Ok⟩
def db30 := MapTree.node 228 (pe 0xc324).1 db14 db29
theorem db30Ok : poolDBValid target db30 := ⟨readPass rootsOk 0xc324,db14Ok,db29Ok⟩
def pairsData : List (Row × Row) := [(0,3),(0,5),(0,10),(0,13),(1,3),(1,6),(1,16),(1,18),(2,3),(2,12),(2,13),(2,17),(2,18),(4,3),(4,13),(4,14),(4,18),(4,19),(7,5),(7,6),(7,9),(7,10),(7,12),(7,14),(7,16),(7,17),(7,19),(8,3),(8,5),(8,6),(8,9),(8,10),(8,14),(8,16),(8,19),(11,5),(11,6),(11,9),(11,10),(11,12),(11,14),(11,16),(11,17),(11,18),(11,19),(15,5),(15,6),(15,9),(15,10),(15,12),(15,13),(15,14),(15,16),(15,17),(15,19)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[992,2304,31744,32768,33024,67650,68578,135300,137604,162948,168324,270600,294152,425356,541200,541680,556560,609266,687764,1015808,1017922,1020036,1024264,1028492,1032720,1034834,1036948,1039062,32505887,32508191,32537631,32538625,32538911,32539681,32540641,32540671,32570401,32570655,32574463,32668831,32776479,32800031,33080881,33081329,33095217,33226421,33521695,33523999,33525919,33530143]
def nd := structPlanChunk words ps 6 55 11
def ne := structPlanRead words ps 6 55 11
theorem prev0Ok : Consistent target raw 0 .nil := trivial
def v1 : MapTree PlanNode := .nil
theorem v1Ok : Consistent target raw 1 v1 := trivial
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def j4 := hybridNode acts v3 db30 3
theorem chk4 {tab : MapTree PlanNode} (h : tab.all j4=true) : Consistent target raw 4 tab := hybridLevel (T:=target) (raw:=raw) (k:=3) (db:=db30) (acts:=acts) (prev:=v3) (tab:=tab) v3Ok db30Ok h
theorem br4 {v l r} (h : j4 v=true) (hl : Consistent target raw 4 l) (hr : Consistent target raw 4 r) : Consistent target raw 4 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=3) (db:=db30) (acts:=acts) (prev:=v3) v3Ok db30Ok h hl hr
def v4b0 := nd 8 0xe1964b00 4 0x1cce288460de88f0baa39ac5108c1b912217146e3898020358e2cb028dcf1300406b28579c5 77 0xb4649e2a346ec9e78c65a2f0a728fc02b467232c8eafd601c440f2c4f963bf89d7390e09ef57c
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v4b0Ok : Consistent target raw 4 v4b0 := chk4 (tab:=v4b0) (by decide +kernel)
def j5 := hybridNode acts v4b0 db30 4
theorem chk5 {tab : MapTree PlanNode} (h : tab.all j5=true) : Consistent target raw 5 tab := hybridLevel (T:=target) (raw:=raw) (k:=4) (db:=db30) (acts:=acts) (prev:=v4b0) (tab:=tab) v4b0Ok db30Ok h
theorem br5 {v l r} (h : j5 v=true) (hl : Consistent target raw 5 l) (hr : Consistent target raw 5 r) : Consistent target raw 5 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=4) (db:=db30) (acts:=acts) (prev:=v4b0) v4b0Ok db30Ok h hl hr
def v5b0 := nd 11 0x261c727b8d196022934647443000 10 0x8cd6219c83a688f0bae3422258ce41d81c685d719ce39d4e23c80390000680036019bab1c58025742e89388f200e40201a00098066eaca142715c338514010800068002e119b901c58a057c4f81388e50082302000034403732688f0baaf91ef0a0084c0800009508dccc0e342eab8870e280210000d0005c23372050b138afadf4a711ca0104604400048806e64d1221715f63e714010981000012a11b99820685c5 77 0x2bb0497a19b79e0737475d822578fdbadcf51a377b1e424567606dcf9dbbc2393594d6dc4c78edd2f2854582f530aced6e92304059ef95b36a4b74916ed6e77ba3f9025ba4797cc19fa7ef399add2395c79d3186c6c296e91c87e5198a22f174b
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b0Ok : Consistent target raw 5 v5b0 := chk5 (tab:=v5b0) (by decide +kernel)
def v5b1 := nd 10 0xb66888dde6655443cca214400 10 0x6e3898028358e288f38c51adf000c14d1a479a1628d6f48080b148f30d0b14687c003053468266858a343d20202c504cc342c61a16908c5550a058e265348f60061b4ad02c4f30d471300104e1c59628195113c6720a80e2c5038c353c8c008169716279c6 77 0x2c77f12adb80dac927276168fbc7bf88814a623b0b46ab7f7c33702e11d849c66543edd7fbe88ec24de67a7f6a995604760cc803595741a80343b06278b5e760a2c06cfd7a2bd7da544e52f830ebbb114dbe07c5ab31875dd6c617c0edd6d6e37
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b1Ok : Consistent target raw 5 v5b1 := chk5 (tab:=v5b1) (by decide +kernel)
def v5b2d := ne 0x353c4c008138a16279c6
def v5b2 := planBranch v5b2d v5b0 v5b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b2Ok : Consistent target raw 5 v5b2 := br5 (v:=v5b2d) (by decide +kernel) v5b0Ok v5b1Ok
def v5b3 := nd 10 0xb66888dde6655443cca214400 10 0x23259ca218b72348e342d0908f108c3b8ea4719f68488b88461dc95048d0b46485944316e468246858c37ad2128b8a038b1c4c381c510881bce1c685d61c16488440dc91a342e30e671442406e4478417187058a2110371c40d0b8c61a16a08c556ba058c26 77 0x2d7d87b5cb381ba20d8b6be945db4aeb8b349a3b5d538c0d4d40c1c93fdaea96deea7beeed6b16d26e6b3fbeb24bb068768c92d609775c761da3b45e28338af8386a98bda2f0a70bb1bf611ea8ed17835acdb31c15914766b705db80e58fe3b13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b3Ok : Consistent target raw 5 v5b3 := chk5 (tab:=v5b3) (by decide +kernel)
def v5b4 := nd 10 0x2888dde6655443cca214400 9 0xc93ce51145c6ba471626649e7288a2e35d238b0b42423c4230f1aa91c685a1211e2118775548e342cc6bce51147c6b1c589e66b1e8288a3ab5d02c4f3186f5a825171ac716309a3259ca218b8a348e342d192ce610c5c4fa4715f6 77 0x1e6b101bef3f31bbdc7cf3572e4e729ff58863e79ab4581b86e55376573cd28c186f1601c8dab9e3d84b1d75d6aeff07cedb6cad995f8d1d383e5bc86ed172b2a6ceec4ed809e5e38594474e58b6c01fb35f8410c6fc63
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b4Ok : Consistent target raw 5 v5b4 := chk5 (tab:=v5b4) (by decide +kernel)
def v5b5d := ne 0x10908f108c3c4ea4719f6
def v5b5 := planBranch v5b5d v5b3 v5b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b5Ok : Consistent target raw 5 v5b5 := br5 (v:=v5b5d) (by decide +kernel) v5b3Ok v5b4Ok
def v5b6d := ne 0x119bc433949ac716009c6
def v5b6 := planBranch v5b6d v5b2 v5b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b6Ok : Consistent target raw 5 v5b6 := br5 (v:=v5b6d) (by decide +kernel) v5b2Ok v5b5Ok
def j6 := hybridNode acts v5b6 db30 5
theorem chk6 {tab : MapTree PlanNode} (h : tab.all j6=true) : Consistent target raw 6 tab := hybridLevel (T:=target) (raw:=raw) (k:=5) (db:=db30) (acts:=acts) (prev:=v5b6) (tab:=tab) v5b6Ok db30Ok h
theorem br6 {v l r} (h : j6 v=true) (hl : Consistent target raw 6 l) (hr : Consistent target raw 6 r) : Consistent target raw 6 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=5) (db:=db30) (acts:=acts) (prev:=v5b6) v5b6Ok db30Ok h hl hr
def v6b0 := nd 11 0x9d70ddbeacd42a5805a000 8 0x3ad67aba538935f901021002d0b050217734b8b104e338a712e013892d91401420000d0605c23372038b108e33a170eef138939c98e4068804074001700cdc7142c4138cf3938b3d5ee4c3e40408c48108494085dc9a468d0b8cfc5f82f54e24bd91100608c088004d100dcc9a23c20b8cfadf3a717cc4f9a5202a4e0440004a806e64ce20685c67a2f2d7bb4226b20184624080a48042ee60d24685c67dcfcde9a7125b2280284604000a4a846e66071a105c6 76 0xe9202116db3b3e196f6e91e5eb00ae2c828482e91e5c1cda4cfe59c82e91cd4d9c07bf9f17d6e91cae3596fb6163f62e91c9f49182469c8d62e91c995fcf9b9219e56e91c87ddc6f94e1f562
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b0Ok : Consistent target raw 6 v6b0 := chk6 (tab:=v6b0) (by decide +kernel)
def v6b1 := nd 10 0x358c06aa7c92132800 7 0xd471300304e1c588479c71a9e460060b4b8b0bc038f08896339074ce1c685d71dcfba35c09c4968f2800c10080681036019bab1c5102719703b776ce1538962e02d9088098c00074001f00cdc70e2c5004c373c8600816d42c790071df1af57bc9c5ee97206424403e6e0400006a806e64ce1c685d6 77 0x5775402758be18dc476abba841eb647e3f5a3dd5d823cdcfc5523cc7ba7784722afb2a1ec5e293a5e4fe3ccf766b87609d2e4661e47fd2e1f41ee922f511cd918ec9662
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b1Ok : Consistent target raw 6 v6b1 := chk6 (tab:=v6b1) (by decide +kernel)
def v6b2d := ne 0x704e0574b36272a01842005a0e08042ee5d540589c6
def v6b2 := planBranch v6b2d v6b0 v6b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b2Ok : Consistent target raw 6 v6b2 := br6 (v:=v6b2d) (by decide +kernel) v6b0Ok v6b1Ok
def v6b3 := nd 10 0x9860a6cd5c414ae15c00 8 0x195e480020a68983cd0b8e32bc9000414d12c99a171c6579120082c183cc342e38caf224010582c998685c71996448460aa8162c7138e332c8908c15901c58e271d5113c6728e70e2c5004e38d4f1300205754e16279c7 77 0xaf1c76cb41f78dc8389578e3b2fcae27c4e5c4abc718e7d67da1097a255e38c6675b87ddf4d12aeef29afd8a355e50195777949db94addaa80cabbb10eb4c5425fc9db55dd6dd62b74ad142ace
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b3Ok : Consistent target raw 6 v6b3 := chk6 (tab:=v6b3) (by decide +kernel)
def v6b4 := nd 10 0x28c7e55c414ae15c00 7 0xbdd38b3d1c803118802109281208934a824685c75889c45003110230210042501268d048d0b8ebdd38b3e1d20104624080a4aa4a2262824685c61a9e468040ac94e2c2038e353c9100414d22e71a171c6a791c0082c17392342e38caf5c00105344b1e685e7 77 0x581a8f6fe0bdcd96225ac0d44f73067db3aa1b9606a014f4f62a9895a3af9f29abcb8a0fd496957cf9478bcff0849c84abe7c2cd20637729f1255e90498d778a876c312
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b4Ok : Consistent target raw 6 v6b4 := chk6 (tab:=v6b4) (by decide +kernel)
def v6b5d := ne 0xcaf5a4010582c798685e7
def v6b5 := planBranch v6b5d v6b3 v6b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b5Ok : Consistent target raw 6 v6b5 := br6 (v:=v6b5d) (by decide +kernel) v6b3Ok v6b4Ok
def v6b6d := ne 0xd4f2300205a54b16279c7
def v6b6 := planBranch v6b6d v6b2 v6b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b6Ok : Consistent target raw 6 v6b6 := br6 (v:=v6b6d) (by decide +kernel) v6b2Ok v6b5Ok
def v6b7 := nd 10 0xcbad7a01ec654f828400 8 0x690d1c500209000e8192610cc943e81e47186a79180102d2b48b080e38d4f248010584e91c685c75889c45802088110008821182934691c685c71a9e470020b149838d0b8ea4d62a711d20104604080a4a9462a6291c685c68444b19c839d48e3421b8eba59ea711c8031000160482818089a56816209c7 77 0xb05f68ec83565735c31d82b346b88f8c65fc55ac1599898fb820b46f7560ac09ec330ffb2fcdcb055f494e6a19a66f49582af8e07fccf2b9068ec156243b052d5fd6f75606d943617d241c67b6
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b7Ok : Consistent target raw 6 v6b7 := chk6 (tab:=v6b7) (by decide +kernel)
def v6b8 := nd 10 0x371a42397898b2fc00 7 0x30d0b50483aa7502c7104e9c542a881c9201840001000000000001a007a040b8262a54ea0589e65348f60082b4ad02c2f00ea6a1e60105654a0785e01d4d43e002069a340e342f3a9552e280210000800000000000f025d0224ca395287d03c2f32930800000010000000000016044b024ab462a6281c685e6 77 0x58331f4881f5c742e56ac1883a022fbee2be98760c24c49c0128e57156b06124e5ec339e1a55e58306121f3cfdc01f372c182edf80f0eb5610c760c15e1d9b633fbc1a3
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b8Ok : Consistent target raw 6 v6b8 := chk6 (tab:=v6b8) (by decide +kernel)
def v6b9d := ne 0xdaf248020595281e401c7
def v6b9 := planBranch v6b9d v6b7 v6b8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b9Ok : Consistent target raw 6 v6b9 := br6 (v:=v6b9d) (by decide +kernel) v6b7Ok v6b8Ok
def v6b10 := nd 10 0x2557f95c414ae15c00 7 0x1996450460ab5962c6138e332c8a08c15ab1c58c271d38af75ec3c80390811080002198293469a071a1728d6f80080a67523cc342e51a1f001034d1a079a109ca343e0020299d41330d0b94687a4050d8a079868427 77 0x58f23641672e084b600ac791b039a139d81b005639a3b294d5bdcc68dcb0b47669f7105a6e91d5849c64b69323c9a00eac24e15427c9f2704c756126f2d5d4c6df2363a
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b10Ok : Consistent target raw 6 v6b10 := chk6 (tab:=v6b10) (by decide +kernel)
def v6b11 := nd 10 0x20a6cd5c414ae15c00 7 0x382c9108c1b9234584071c7059221103724592342e38e272404306e44c1c685c71c56480860dc89648d0b8e382c510881b8e3491a171c7038a2118371c38d082e398685a824153ae81c58c27 77 0x5a2f141996669a3ba7bad17889578af55305edd68bc2f7d1e2777567b4b45e1752e2e1267fbda5a2f0b1448ea93f53ebad178359e361017b4d7566b7037d555c545b12a
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b11Ok : Consistent target raw 6 v6b11 := chk6 (tab:=v6b11) (by decide +kernel)
def v6b12d := ne 0xe6f21426054b4b1e401c7
def v6b12 := planBranch v6b12d v6b10 v6b11
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b12Ok : Consistent target raw 6 v6b12 := br6 (v:=v6b12d) (by decide +kernel) v6b10Ok v6b11Ok
def v6b13d := ne 0x18685a4241534281c58e27
def v6b13 := planBranch v6b13d v6b9 v6b12
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b13Ok : Consistent target raw 6 v6b13 := br6 (v:=v6b13d) (by decide +kernel) v6b9Ok v6b12Ok
def v6b14d := ne 0xba59ba711d201042005a0e0b8e222550a0589c6
def v6b14 := planBranch v6b14d v6b6 v6b13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b14Ok : Consistent target raw 6 v6b14 := br6 (v:=v6b14d) (by decide +kernel) v6b6Ok v6b13Ok
def v6b15 := nd 10 0xa9e507e5a2414ae15c00 8 0x14527150aa249c900b20000800000000000d001d0205c0b556270e2c4f3186f5a42616e40b1c58e271c4eb28860dc89638d0bce382c8d0881c5640716271d8fb354e23a40208400341c178a5458a038b138c382c8d08c1c5224584071c705918110382a8162c4e38e0b2302305ac0b16209c7 77 0xb4976935b0e23e5ba61da47a130eb1b948880cad22716e82385c66476968d866f04c8c2a7a1b2b46bbc249c393b38c61da353d61cf03dd54a55ad19819a2c4943f0d76568cbf272de5027a6532
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b15Ok : Consistent target raw 6 v6b15 := chk6 (tab:=v6b15) (by decide +kernel)
def v6b16 := nd 10 0x2fca95e663d3815c00 7 0x4648394441ee3a91c57c078c90780883e28d038d084ec7c2000000004000000000048b068082f34a8ae4281c589a1222e2120b7254122c203c648394441ee4681c684276489c5918e9400c20000080000000000f1214010540d515c75048d0b186f5a8261f13871638827 77 0x5afa5176a3a560d381ead78620af501529899b96bacf442e9b511718c3b5d538c076a908294ab5aea96c50fc0538b8372d75498eae95ba482b476937328c51bc286395a
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b16Ok : Consistent target raw 6 v6b16 := chk6 (tab:=v6b16) (by decide +kernel)
def v6b17d := ne 0x29a23b0060f158e1c589e7
def v6b17 := planBranch v6b17d v6b15 v6b16
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b17Ok : Consistent target raw 6 v6b17 := br6 (v:=v6b17d) (by decide +kernel) v6b15Ok v6b16Ok
def v6b18 := nd 10 0xf03149cdd25ecae15c00 8 0x186f5a82616eacb1c58c275b8a2944a7127ca0184a0c3a000b816aac4ea4716266189c5848ea500c27021d0004eab55627d238b0b2f95149c474800613810ac002a05aab13a91c685a3259cc220f89d48e2be03b266102c01880000400000000005110e8082714acae3e81c591a1211e2118772675238d0bc2423c4240ee3a93071a17 77 0xb7848534cbefe3c2c015b01e24337f83a5d830ed809c805a3a8e9ae8c76c04e3eb8d883a32da3b600fd8efbcf64f263d5affc10e0107fdb4e18ed7da2ee546185cb6f756bec344ff28e5d85e92
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b18Ok : Consistent target raw 6 v6b18 := chk6 (tab:=v6b18) (by decide +kernel)
def v6b19 := nd 10 0x20a6cd5c414ae15c00 7 0x363c8a118156b2c589e71c6c39142202b5638b13ce3aa6240ce60d53a9a0589c78444b19c62b14d038d0b8e353c8e00816291c685e71d531206730aa9d40b13ce3c66810ce51d43e81e179c7 77 0x761fda3751f10d3c35afb0fecfe8f751ffa1ad7d7fc1b6dc4bf732121bebfcae452421a0bef7df558a2212e60f0b30befaa46c9988d460cc4c37d520bec7364aefb39bb
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b19Ok : Consistent target raw 6 v6b19 := chk6 (tab:=v6b19) (by decide +kernel)
def v6b20d := ne 0x422258ce41d8a071a179c7
def v6b20 := planBranch v6b20d v6b18 v6b19
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b20Ok : Consistent target raw 6 v6b20 := br6 (v:=v6b20d) (by decide +kernel) v6b18Ok v6b19Ok
def v6b21d := ne 0xaa9452711d2001840000100000000001e0428020a816aab8ea471a16
def v6b21 := planBranch v6b21d v6b17 v6b20
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b21Ok : Consistent target raw 6 v6b21 := br6 (v:=v6b21d) (by decide +kernel) v6b17Ok v6b20Ok
def v6b22 := nd 10 0x9860a6cd5c414ae15c00 8 0x5444f19c61dc85038b138f08890338c5b8ea091a171d9241d4218a9d74d038b13aa2278ce417138716279c71c9e4684c0a96503c8038ec6a0e511074eba0716279c7279142302ad548b080e3c22258ce3153aa91c685c7 77 0xf0061e070c3c533a50df802651028dc59d11befbc8c93ecfd09a9ba527dd8e1a36908811ba61bedc7ed8bd6e84295a19f6db64d5401a1a079a4fb6a85ebd8264c010867db542d0151ff2c66373
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b22Ok : Consistent target raw 6 v6b22 := chk6 (tab:=v6b22) (by decide +kernel)
def v6b23 := nd 10 0x20a6cd5c414ae15c00 7 0xc1bce51187b8ea471a179d5113c6718789d40e2c4f3c66810ce51f13e81c585e78444b19c62e275038d0bcf19a0433947b8fa0716471e1112c6718b71d48e342e3aa2278ce30f14281c589c7 77 0x7828b4eab7b3bae10befc0f896e755a7e6a2437e079a6699cc77eb25bbf03cd3292c3da206f7df8179300ccb8e2f5a6efc096ece6a685113e5f7e024f1518181ed0b61b
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b23Ok : Consistent target raw 6 v6b23 := chk6 (tab:=v6b23) (by decide +kernel)
def v6b24d := ne 0x422240ce31713a824685c7
def v6b24 := planBranch v6b24d v6b22 v6b23
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b24Ok : Consistent target raw 6 v6b24 := br6 (v:=v6b24d) (by decide +kernel) v6b22Ok v6b23Ok
def v6b25 := nd 10 0x20a6cd5c414ae15c00 7 0x19da711600820004a0205852a0c6b1c588271d5113c6710389d4d038b13c66810ce51713e9a0716178444b19c41e275340e342ea889e33881b8ea681c589e334086728b71f4d038b0bc22258ce20ee3a9a071a17 77 0x78e03b79efb9ead12a4fc6aa042a51e0c01fc37e3525d0b1ae3eb711bbf1a92e79eb4bd86657df8cf13346ff9c65e486fc6734f8f63b549b4b77e339a7b06d8e6a35efb
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b25Ok : Consistent target raw 6 v6b25 := chk6 (tab:=v6b25) (by decide +kernel)
def v6b26 := nd 10 0x2567fda8544fa15c00 7 0x389d6610c1c6e38716279c70592611038dc80e2c4e3c2485942416eb281c59007649e7288c3e355238b080f1920e51107baaa4716101d74ae14e23a402080089400030b5418d740e2c413c2485a82416eae81c58827 77 0x7a33cdb0cd718b96986fd0efb94218e85029437e6d00d76ab43cd93433f3568b0312b1a67b819f9a51830af16819810cfccde3e49b26719b6d27e65669e1702a4644a93
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b26Ok : Consistent target raw 6 v6b26 := chk6 (tab:=v6b26) (by decide +kernel)
def v6b27d := ne 0x306f394461eeacb1c589e7
def v6b27 := planBranch v6b27d v6b25 v6b26
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b27Ok : Consistent target raw 6 v6b27 := br6 (v:=v6b27d) (by decide +kernel) v6b25Ok v6b26Ok
def v6b28d := ne 0x324f394461f13a91c58a17
def v6b28 := planBranch v6b28d v6b24 v6b27
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b28Ok : Consistent target raw 6 v6b28 := br6 (v:=v6b28d) (by decide +kernel) v6b24Ok v6b27Ok
def v6b29d := ne 0x33b4e228018a001284806188815ae816209c7
def v6b29 := planBranch v6b29d v6b21 v6b28
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b29Ok : Consistent target raw 6 v6b29 := br6 (v:=v6b29d) (by decide +kernel) v6b21Ok v6b28Ok
def v6b30d := ne 0xe0b2302305ac0c16101c7
def v6b30 := planBranch v6b30d v6b14 v6b29
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b30Ok : Consistent target raw 6 v6b30 := br6 (v:=v6b30d) (by decide +kernel) v6b14Ok v6b29Ok
def j7 := hybridNode acts v6b30 db30 6
theorem chk7 {tab : MapTree PlanNode} (h : tab.all j7=true) : Consistent target raw 7 tab := hybridLevel (T:=target) (raw:=raw) (k:=6) (db:=db30) (acts:=acts) (prev:=v6b30) (tab:=tab) v6b30Ok db30Ok h
theorem br7 {v l r} (h : j7 v=true) (hl : Consistent target raw 7 l) (hr : Consistent target raw 7 r) : Consistent target raw 7 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=6) (db:=db30) (acts:=acts) (prev:=v6b30) v6b30Ok db30Ok h hl hr
def v7b0 := nd 11 0x3faf21c6d54e47bc75aa7c87e800 10 0x10919b27167abdcb00120018082203333124403a7021772691a2c2038f0ba15bd767a9c4b48da490202333120427a7020772c9122c2038ec059b3c27a8cf5389a8a31634902005e6624084a4a048ee4d22c91a171d7ab017eab1d38968db5206920400c8cc48c0044108d9c9a260e342e3b01786bdd38925d96a100788c48c084010959c9a2592342e3bcb4e2bdde1136d257f940889c48509490085dc99c692342e3bee7daf957aa712c836885212c821100413702200535403732670e3420b8f0760fb554e2bde0e1a93096494404e6634280f4c042ee60d24584071db5b424e2f4db6176db85360060449b440128cc0810149508ddcc1838d0b8cf6db3b424e2b21b41b8d46dd00002349a2008e6624080a4a84aee60b24685c6 76 0xe91cd4d90425f20aeade91cca93131e31214ede91cc91e7006329f42de91cb3efc8b30072c73e91cb318704dd61bc73e91cb0c3ce35d8f146de91c9f41c59394f6b79e91c995f13458a3352de91c8d8594d6d02713ae91c8cae3c71a5d013a
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b0Ok : Consistent target raw 7 v7b0 := chk7 (tab:=v7b0) (by decide +kernel)
def v7b1 := nd 11 0x735cdb60641b8e5366e06a000 9 0x2c680a9c5a73705966892492544481413488120c800740c9308ceca1e58f238ce05bcae94e2493d5dcd902225003d0f04021772ea9c2c4138eb8dbcb42764cf5389a30958d2688003031002d0e050307734a962c4138ededbf3365789c5b01a32d249d8da2d4652204831002d0605c31772a8162c4e338466caf938b802edb69260c6d12a36910251880068302e11bb96407162719ddb8a772b81389634433082988ca200108c04074181f00cdc70e2c4204e3c3886ed6138ae98646b092592510139a801783ca010bb9755016101c788ad099eae94e258618492c921101998901681ca810bb9a5c584201c78630bdd7b3d4e25a46d248801198801687ca8103b9a54c16101c7 76 0xe9715d37f3bbaab23fae9203861d198388538de9201f9504e13e0d34de91f4e3ddb9c676045ae91f4d550f81324045ae91e5b9c7d45cab3a99e91d965350867ed012de91d7bf4cc8c86efaade91d7bb1b9861ec20ed
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b1Ok : Consistent target raw 7 v7b1 := chk7 (tab:=v7b1) (by decide +kernel)
def v7b2d := ne 0x353c8600c16d42c784201c8
def v7b2 := planBranch v7b2d v7b0 v7b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b2Ok : Consistent target raw 7 v7b2 := br7 (v:=v7b2d) (by decide +kernel) v7b0Ok v7b1Ok
def v7b3 := nd 11 0x4ef856f39b8b144ce67475800 9 0x153a9e4e2af0946e03940749400f4381708c54a9c58b13ce3a874e2a9d5f13ca702a40789440f4181708c54b1c38b13ce38d4f1300305754e1617807206a79180182d2a58b0bc039098890339036542c785e01c858eb19388e1000c2102312010423052689638d0bce42c6560b2d4ea712cb8d100193702dd1324ca315287963c2f38eb2149a711d5064005c8c0896149528c54c1638d0bce3af75ecc0938b015fe6a92e16d8440017998918400029bb7934681c68427 77 0x15dd5f02b33b202a91b2aeeaf7a133cb66c48d957750e102a2706863a16bba83ee7b7ca3f41c8b5dd41cf5f439cd7e7abaee9abd8f58900a8ce5d774d28988d67afe954abba6628f6e6ba20bd24ec0adf86e98cd74a59b
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b3Ok : Consistent target raw 7 v7b3 := chk7 (tab:=v7b3) (by decide +kernel)
def v7b4 := nd 10 0x2e8a2e2e7457445cba17400 9 0x353c5100414ce2e724685c81a9e470040b05ce48b080e40caf5c00105338b1e61a17a065792001029a258f342139032bc3000414ce30798685c8195e180020a67164cc342e40caf224020582c798684272066591211829a058e2c71390332c0a090154e2c58e209c8 77 0x15f3e2dcd01b60026ea9af9f0b342362d8b47b4d7a40ea66988aebfbca6bc71d8af81370763a535e38dea2b2874f23329af1c6ee5ad111266194d78e317ffc265c1b4ca6bbbca2030b7ae082c935dde504c23a9ae55649
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b4Ok : Consistent target raw 7 v7b4 := chk7 (tab:=v7b4) (by decide +kernel)
def v7b5d := ne 0x332c0a090158e1c58e209c8
def v7b5 := planBranch v7b5d v7b3 v7b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b5Ok : Consistent target raw 7 v7b5 := br7 (v:=v7b5d) (by decide +kernel) v7b3Ok v7b4Ok
def v7b6d := ne 0x82706963acb4e25db70b6d101199000881d2611959950b1e401c7
def v7b6 := planBranch v7b6d v7b2 v7b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b6Ok : Consistent target raw 7 v7b6 := br7 (v:=v7b6d) (by decide +kernel) v7b2Ok v7b5Ok
def v7b7 := nd 11 0x32adf8a9d249e32eb4185002e800 10 0x5d2cf5388e040288480b006540c044d2b40b08403909889033903654a0784201c85ee9c59e8f280491882200d381208934a8245840721622ff67e9c49842008108118508821080934681c684272174a7159acc5ac161043440366a005e0f2b8e222550a0584071da5b4a610a553896345105b4400a8dc03744cb308644a1f40f084e3af7646c1538b242c830c0c12110171b891a1092a0288933a824685c75ee9c551b526aa58820d100d998d0a03d3e928898a0916101c758ad097f3404e25dc04320a61100323392248525521113140e342138e353c9100814d22e716101c8 77 0x2c0d5de28124715396db606aec962178387a4d3b0351edf63509738fb6d81a89d486141b135bcec0d43b79bfbd67df8f5606a19c6509856f627ab0350c59a6fe78305dd581a8053a4c32868b1eac0d401cfc8e878037755f3e51e237a619408e9
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b7Ok : Consistent target raw 7 v7b7 := chk7 (tab:=v7b7) (by decide +kernel)
def v7b8 := nd 11 0x47e842f11842453d050071800 9 0xd4f248020584e91c58407206a78980102a9d4982c2039108896338c54cea4c1c685c84e2b394fa9e272e0480b12801e84eae018a953a916101c750eb0960a71247f200101d2712340135403152675238d0b8e353c8e008162930716101c84e2a8d498ea480691850e86d2e518a98a4716101c74c44819ca19d48e2c2180e43355bccd96c2712e034127180d1019188a968382e3088934281c589c7 77 0x160accc4bc16afdbce91b05601759d8857a3ab4d82b002372f75ee952a6c157fa86da028abb0f560abfae5fdce11bb7bab055f49488769673ab4d82af8e050b770bf61eac15624398c815009d23606cc080c3042f90eda
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b8Ok : Consistent target raw 7 v7b8 := chk7 (tab:=v7b8) (by decide +kernel)
def v7b9d := ne 0x5d2ba96f2884e2588888805a2080199a881e8582e0888953a816209c7
def v7b9 := planBranch v7b9d v7b7 v7b8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b9Ok : Consistent target raw 7 v7b9 := br7 (v:=v7b9d) (by decide +kernel) v7b7Ok v7b8Ok
def v7b10 := nd 11 0x7d0d896ca513a050c6386d800 9 0x61a16a09474cea0716388284e2a1543a83257d3b17080131000040000000000068e1e8102e018a933a81c589e7532a7d4629e4e258d46894404260001000000000001a007a07ab8262a54ea0585e01d46a9953a9c54616d08db4403e60001000000000001e0cba074b8072a50ea0785e01d38a8752aa5c9c3a0ca80e100004000000000007891ea1326518a933e81c585e74e2a4147a8751a59488989a2405260001000000000001e246b426a8062a4cea071a179d51a934e2a3097672024400010000000000016147a074bb462a6281c585e01d38b2a69c39092100609808740e9700664a1d40f200e3b484e2d154ab082c40b20369101519310ea1b26108c933e81c591c7 77 0x160cc7ac3dc4de182f71b0620d51762b1aeb56d58305df7c24c2e8d61eac182edc80dca304b0f560c17598de49c137e7ab060bac0ccfec349bdd5830578737c34df561eac17da3820c14d7c10f560bed075dd6f14f2e7a
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b10Ok : Consistent target raw 7 v7b10 := chk7 (tab:=v7b10) (by decide +kernel)
def v7b11 := nd 11 0x59ea831b207b4b4ce69072000 9 0x174ae65ca9c571ae4345491246422006068285a00018efec4eba0716209c70590a11829da58e2c8039104e0ab624e2dc0b1b0db6d10121a010601d26119d14b0b1e401c71996450460a759638b184e42e372cba538935969a400789040b428030c5d8ad658b104e3ae05c6e69b12712c6d481a4d20400ccd040b4080b08dd8b5638b104e3a87506b6d389283fd5480e928e1e8002e89ca933a9a0716274e2a1d4ab0a27d2aa800d13891e8012659ca933e9a07161750e9c57aaf45f0bc8d26436d8d10141b891ac012a898a933a9a071a17 77 0x166b6ee541ab5cf60f52b2dce8c0a2362ad43d0d910999da6b7e05c7f2ac791ad4ee25dcb49c3363c8c3dc62119c3362ab1e46179cafb3389b1558e734511a9ca8a55b6ac7345874b8cc5bed4f5639a2c231819f3523ba
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b11Ok : Consistent target raw 7 v7b11 := chk7 (tab:=v7b11) (by decide +kernel)
def v7b12d := ne 0x51a1f001434cea079868428
def v7b12 := planBranch v7b12d v7b10 v7b11
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b12Ok : Consistent target raw 7 v7b12 := br7 (v:=v7b12d) (by decide +kernel) v7b10Ok v7b11Ok
def v7b13d := ne 0x353c5200815533a916101c8
def v7b13 := planBranch v7b13d v7b9 v7b12
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b13Ok : Consistent target raw 7 v7b13 := br7 (v:=v7b13d) (by decide +kernel) v7b9Ok v7b12Ok
def v7b14d := ne 0x353c4d008158e9c916101c8
def v7b14 := planBranch v7b14d v7b6 v7b13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b14Ok : Consistent target raw 7 v7b14 := br7 (v:=v7b14d) (by decide +kernel) v7b6Ok v7b13Ok
def v7b15 := nd 10 0xfffa2d16e8a2ddb5f92131000 10 0x4e2a8597b2e65a5a3240088080dc48508ebf0254589c48b080e38e0b1302307054e2c5882720705918118382a8162c20390382c4c08c1c1538c16101c81c16460480b58162c2100e436063e9c471594005484583418178a54572058e2c4e38e0b2442306e48b245840720713920220372258e3421390382c5108c1b8e34916101c85d8dad38b6c25fa804a80f13891a0282a14a8ae38c1c685c7 77 0x2d1a9a0f60e2a5eb58f568cc09bdd4ad22121c9b464b3d7a9cdb42e7b4da325976a25480b1bda6d1929aa19f42e0f91d368bec76d0587a2bb5b2b45e2255849250ce322da2f0b8f96b4f7ddf72ed17858a0cea88fdcd0b68bc2076e8e58de2292
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b15Ok : Consistent target raw 7 v7b15 := chk7 (tab:=v7b15) (by decide +kernel)
def v7b16 := nd 11 0x5ad95ef01611f73342e82e800 9 0xc37ad4138f71c58e2c710509c553a8a54c4b75364060800020000000000034107438170ad5571c58e2c4f3a8a55eac07528480a100004000000000007800e2982755aaae3cb1c585e7558aad4527124a8fc803040001000000000001e04294a0a856aab8e2c71a179d57b616569c5b816523448068c988750c138a54571e58e2c8e3aa2278ce417158e1c58827219caec5bca2538966cc0886502005e6a207a060f812a2c4e1c588271c70591a11838ac80e2c20390382c4d08c1c5638916101c8 77 0x1691e81b01ed154ad649b48b10c7976cd4808d95a44df2148334d18954ad226f8dbb901f37bd256910d7621ff2881d552b46c31ee5f779682be4da35dd4d6ab55e3f3b6ad1ab839c7bbae6a0ad368d5bf221b2ee363569
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b16Ok : Consistent target raw 7 v7b16 := chk7 (tab:=v7b16) (by decide +kernel)
def v7b17d := ne 0x4e2cc98f8ea480693810793d2f14a8b140716101c7
def v7b17 := planBranch v7b17d v7b15 v7b16
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b17Ok : Consistent target raw 7 v7b17 := br7 (v:=v7b17d) (by decide +kernel) v7b15Ok v7b16Ok
def v7b18 := nd 11 0x74fd1b6be4ab9e51261c2e800 9 0x5c0b856f2715d8a24db24551a0880a4d458f400171354589d40e2c413a715d8c35841250037901c27123d0004e2d59627d038b084ebf97e2715d8c18b2129b6da0880b4dc48da00151356589d40e34213af05bc9c5763212e59222612202930000080000000000d163d0907c09515c75038b104ead198b1f4e24bd7202240000100000000001e241e034bcd2a2b90a0716101d97b2e5689c596964293610202430000080000000000f121401afc0d515c75048b080ebb1843264e24b5aa36407080000200000000003c48f444338a54571f40e2c213afe5f8bb138b222c7122db608281003930000080000000000f12368105409515c75038d084ed89d661103c563871617808 77 0x16bc5a672c5215a93adab5e180b45b8a72fa73d5af0c0545cb22ad41eead759e25eb83027f9db56baa4f20db065a47c7ab5d5263a5c2be52d63d5aea93095382e7d789ead754981c137ec973775692d1bf0672f7996169
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b18Ok : Consistent target raw 7 v7b18 := chk7 (tab:=v7b18) (by decide +kernel)
def v7b19 := nd 11 0x425790dad872b13962e82e800 9 0x13312067386a9d40b0bc0390988903390350ea0785e01c88cd0219cc4a67d038b0bce4422258ce41d33a81c685e7213112067286c5038b0bc0390c258daa15149c4bb2920232110080d4dc0874029702d5589d48e2c203af0654cad38ab42ed010b4404060000100000000001c443b034b812b2b8ea0716401e3241ca220f72675238b0810c93ce511c7b8ea4c1c58408 77 0x1d520bfaa37f44f389d2ea905f579ad456944e975482f590343558ebf4baa417a999182372d225d520a5e80dd0ccd89d2b60271f56899192623d5affc10800df6d1221ead7da2ee3cd6c4ce9d236bec344f3638559f569
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b19Ok : Consistent target raw 7 v7b19 := chk7 (tab:=v7b19) (by decide +kernel)
def v7b20d := ne 0x56cad138a8a279529080d100000400000000007810e0cd2e05aaae3a91c58407
def v7b20 := planBranch v7b20d v7b18 v7b19
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b20Ok : Consistent target raw 7 v7b20 := br7 (v:=v7b20d) (by decide +kernel) v7b18Ok v7b19Ok
def v7b21d := ne 0x532a854628a4e2585a51a251013980004000000000007800eb1d2e05aab13871617807
def v7b21 := planBranch v7b21d v7b17 v7b20
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b21Ok : Consistent target raw 7 v7b21 := br7 (v:=v7b21d) (by decide +kernel) v7b17Ok v7b20Ok
def v7b22 := nd 10 0xd16e8a2e2e7457445cba17400 10 0x6c391422029d658e2c4f390a8890338c34cea681c589c84cc4819ce1aa75340b080e4466810ce61d33e9a071617221112c6718a99d4d038d0b909889033903629a0716101c81a9e260060aa7522c2f00e4262240ce40d43a91e17807221112c6720e99d48e342f390353c8e00c16291c585e01c8 77 0x3b0feccfe3875f2d0705d7fc190f99363798832ebfcbb25db085dfbae975fe5d0162ca70be6f4baff2e7dc8dbb10aaa25d7f95c898bed39975d2eab1512313a89ea2ce97558a852c94166cd674baac53fd1703c1347225d5628883fd2dbae59d2
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b22Ok : Consistent target raw 7 v7b22 := chk7 (tab:=v7b22) (by decide +kernel)
def v7b23 := nd 10 0x2e8a2e2e7457445cba17400 9 0x9889033903b8ea0916101c88cd0219cc4dc7d038b084e4422240ce41ee3a81c6842721311206728789c38b0bc0390a889e33905b8e2c716279c88cd0219cc4dc79638b0bce4422258ce41ee38b1c685e72131120672069d940e2c8039098890339034eaa4716101c8 77 0x1e009943fe71b5f5ddd2f004c9f83e679a309e9780264f64e20be6f344bbb16ea2903b2b5213a5dd75695a5d9d3e0430aeeb9622827c864b2b55775cb10e42d123b03fabb71fb3690925d765495db542d0095a9247fa4a
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b23Ok : Consistent target raw 7 v7b23 := chk7 (tab:=v7b23) (by decide +kernel)
def v7b24d := ne 0x19dae66749c4990801c48084a1205842204eba0716209c8
def v7b24 := planBranch v7b24d v7b22 v7b23
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b24Ok : Consistent target raw 7 v7b24 := br7 (v:=v7b24d) (by decide +kernel) v7b22Ok v7b23Ok
def v7b25 := nd 10 0x2e8a2e2e7457445cba17400 9 0x9889033901c4ea0716178084c44819c81dc75038b200e4262240ce40ee3a91c58407215113c6720b89d40e2c413909889033903c50a0716101c84c44819c81e275048b080e4466810ce62713e81c5842722111206720f89d40e3421390a889e33905b8ea0716209c8 77 0x1e079a6519c253c275d2f02f25f59920a4a5ce97812dd9ca5bb202e274bc049dc7be7c9df2d865e0224c2f72d335e19d2f01124c1a81252fa4e97808924cf9761ebdff4bc0449239431880a7225e00c38fa8adba900032
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b25Ok : Consistent target raw 7 v7b25 := chk7 (tab:=v7b25) (by decide +kernel)
def v7b26 := nd 10 0x338b6e7e885c459cba17400 9 0x389d661103c6e38716178084c44819c81e371c38b200e42a2278ce4171b8e1c588272070592611838dc80e2c20390382c5108c1c6e38916101c84c44819c81dd61638b200e43626c29c47080061201128401614a82eacb1c5882721311206718389d4d038b081098890338c1b8ea681c58408 77 0x1e8cc91a1271777309d2f464f63f131e6575ce97a1df6635fb5caa800cbd0ea6efdfb8ae1d5ba5e87534d2db16e0fddd2f1f0f050638b2f6e89178da0f42e2ff35e39e0bc6a4b9e6348351cc3a5e339a7afb138624f5d2
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b26Ok : Consistent target raw 7 v7b26 := chk7 (tab:=v7b26) (by decide +kernel)
def v7b27d := ne 0xc1bce511c9b8ea471617808
def v7b27 := planBranch v7b27d v7b25 v7b26
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b27Ok : Consistent target raw 7 v7b27 := br7 (v:=v7b27d) (by decide +kernel) v7b25Ok v7b26Ok
def v7b28d := ne 0x9889033903b90a0716101c8
def v7b28 := planBranch v7b28d v7b24 v7b27
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b28Ok : Consistent target raw 7 v7b28 := br7 (v:=v7b28d) (by decide +kernel) v7b24Ok v7b27Ok
def v7b29d := ne 0xa8890339054cea0716279c8
def v7b29 := planBranch v7b29d v7b21 v7b28
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b29Ok : Consistent target raw 7 v7b29 := br7 (v:=v7b29d) (by decide +kernel) v7b21Ok v7b28Ok
def v7b30d := ne 0x6cecb538b68272b007280f13890a1282a14a8ae38b24685c7
def v7b30 := planBranch v7b30d v7b14 v7b29
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b30Ok : Consistent target raw 7 v7b30 := br7 (v:=v7b30d) (by decide +kernel) v7b14Ok v7b29Ok
def j8 := hybridNode acts v7b30 db30 7
theorem chk8 {tab : MapTree PlanNode} (h : tab.all j8=true) : Consistent target raw 8 tab := hybridLevel (T:=target) (raw:=raw) (k:=7) (db:=db30) (acts:=acts) (prev:=v7b30) (tab:=tab) v7b30Ok db30Ok h
theorem br8 {v l r} (h : j8 v=true) (hl : Consistent target raw 8 l) (hr : Consistent target raw 8 r) : Consistent target raw 8 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=7) (db:=db30) (acts:=acts) (prev:=v7b30) v7b30Ok db30Ok h hl hr
def v8b0 := nd 11 0xfcbafacb4756928f092800 8 0x1071bb2715a2dddae1a3112411249200000003b23691206c35003d0fd5c21772a7182c2038e9c56bad36e6dd1a89a0ab4db0912c0000000b52b1b440d66e24284f5f842ee58e24584071e062cb6b6d8563271356db6db2926c92d94442e30da440d86e01ba26598476e50f2c784271d6ca715eadadb6164b24c32425a72124080b25b91a20703712340535423772671838d0b8ef096ca71580d9db41a4b3092e325c92924400b26371a20703712342525425772671648d0b8edd938ac86eed08b208124100001060c6c048902e19850e87d2e11bb9830716101c76e69c564374684581a4022412000020c181b0912066331a1407a7c2577305922c2038ed95a136d5909c4bb6dc6db49b45b21b2092a30d829103a19c9124292a91bb982c71a109c7 76 0xe91ca74702a44aa0811e91ca586de23eb29811e91ca5253da7533ce11e91ca4e9937116fe751e91ca4123b0beca7751e91c8d84d880c840811e91c8cad801b9de9811e91c8c46d1833848751
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b0Ok : Consistent target raw 8 v8b0 := chk8 (tab:=v8b0) (by decide +kernel)
def v8b1 := nd 11 0xeb7952a3c406668888d000 8 0x1afad95c0af9389636d924a1036498416490246c90881c8d440f4181f08ddcb1c38b104e3c376b8b5d74a712c44849860849649241440a06a407a0fa8042ee5d538584201c85af0c62334267a9c4d5091a91411a493408004b31202d07950307734a962c2100e443c87b04d63acb4e269246edb6d74491a2008a6609a207498474e6542c784201c884f0ae1533667a9c4d221150da92249a081004b33124407a7024772691648b080e43fd7f8b1d80a712c2493099232c161b6c220002d1989185088211b39344b1c68427220fb514e2bde1396146108932424b24a2890289b892a03d7010bb9338d2458407221a2715a2d819b1606124012410000010d85034890349a801783cae18bb9540b16101c7 76 0xe91f4a4181e434cba71e91d933fc2e9815b744e91d7a72f63286e3704e91d77f50e8734c106ae91cc91db3b02ab8b04e91cb2b1055f689428ae91cb0c311dfd10ab44e91ca91bccedb036811
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b1Ok : Consistent target raw 8 v8b1 := chk8 (tab:=v8b1) (by decide +kernel)
def v8b2d := ne 0x9c5aead36c0cd8b24012410000011244c048902e1b810793d2e11bb9640716101c7
def v8b2 := planBranch v8b2d v8b0 v8b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b2Ok : Consistent target raw 8 v8b2 := br8 (v:=v8b2d) (by decide +kernel) v8b0Ok v8b1Ok
def v8b3 := nd 11 0xf79baee24ae6f895498800 8 0xab1602ab50e9c4b204920a88805a011000946e246b4a6a8462a4ce2c71a179c85529c56429324a15c4b29025230a3d07a5ca3153058e2c2f00e42e15c0b7938ad95066da6d964900001b6ac2400c20400359a8e1e8002eabfb933a81c588276269c56ca956105d4092481249200000009651200ca6e247a004986ffe4cfa0716109d7a2f55f8bf938ad951c7db4db2c92dad496dc70c6c22400359b891b4012aabbf933a81c68427580dc538b70596d38d30000052580040c0001460602206b36021d07a5c233b287163c8038f01138b4f58cdc1b09b6db6d80a24d815b08465c6d2206832621d4364c237b2679638b238edf5afb365749c5b01a38cb7196db9137256db50a8cb69103a988a968302e31bb9340b1c589c7 77 0xaee9a455dae80beea54d774cc51beb7f247d5a5d81aeb440d473a32732ec0ad097f897287a739760568405a2576eb03cba5c5747fcc65a09d045d2e2b7a994fc2273422e91f4bdfb0132bd7a71
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b3Ok : Consistent target raw 8 v8b3 := chk8 (tab:=v8b3) (by decide +kernel)
def v8b4 := nd 11 0x123e163c95ca79c7c800 7 0x6a78a2010299c5ce48b080e48caf0c00205338b1e61a109c91996050480a671638b1c41392a9d43a715744f9e6b36e80d7940e09470f4381708c5499c58e2c4f390aa552a715a2a78b23184892c0102612204735003d07d5c23152a7162c2f00e42a94e2a9569a872e20494040db6880dcdc48f59e9708c54b1c38b0bc0390b0154acb54a9c54e9a04a8a4088d02406e6e0dba0f4b8462a50e2c785e01c8 77 0x57cf8b731157fe101602bc71bac7de676e892815dde4dedf82072ccc60aeeaf6e6841463903e4d774d2c24940d2dfd5a6bba69440b1d02cbead35dd34a0e22b7a96f569
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b4Ok : Consistent target raw 8 v8b4 := chk8 (tab:=v8b4) (by decide +kernel)
def v8b5d := ne 0x1582874e2b1895589f407aca05c4e247aa6c99462a4cf2c716179c8
def v8b5 := planBranch v8b5d v8b3 v8b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b5Ok : Consistent target raw 8 v8b5 := br8 (v:=v8b5d) (by decide +kernel) v8b3Ok v8b4Ok
def v8b6d := ne 0x1bcb5f5b2b555e271340c32497606c93082c921c8c12110391a881e8702e18bb9538b16209c7
def v8b6 := planBranch v8b6d v8b2 v8b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b6Ok : Consistent target raw 8 v8b6 := br8 (v:=v8b6d) (by decide +kernel) v8b2Ok v8b5Ok
def v8b7 := nd 11 0xf539eebf4626c491896800 8 0x271598a354393bb3057c4cfe40c89c4af4669700c5499d48e2c20390ce56f2d95e0a0d389a402461b860b080cc0248d9211006c351c3d0b07c01112675038b104e427162ca3598b362e42200890888646110231b899783d2e3088934281c584072174b1c62cbc14fa716b87e89c44a2980183626890279a981e81eae0888953a81610807218b2f051a9c5ad97006924d18086a06890249b83ee81d2e00c8943a81e10807217bb2e4e2c7146b2f6a2798643324680840642d10279b893a01d7e0288933a8245840721a5b165b2c214aa71356d10520ca2100e364a44015cdc48f54db30844499f40e2c21390b096cafe5f8a35389b603920ad10442096036e405a200d66e246d426a802224cea071a109c8 77 0xb055fd72a0bc04ea748d81b2f5b4d59cc8713c6c0d436bd68aaf0ce523606a1aa95241b67b291b0350cd727fb0a35948d81a862ca469ba1e8a46c0d430c64eb57afb123606a184be30e82d91d1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b7Ok : Consistent target raw 8 v8b7 := chk8 (tab:=v8b7) (by decide +kernel)
def v8b8 := nd 11 0xec7a26bf4776cc96c80800 8 0xab5b9a716e8cb4ba092909240810612204737121407afc29515c71648b080e42ec6c2abd3893fd6abd930900b89c48f54c338a54571e58e2c21390d957636d6c69c4b1b6c34922c864131808802a1b891b5282a14a8ae38b1c6842721b0410822d8938b7035b5bb0cb6b75b8ca204534620c83a4c237a2761638b200e4392722d8971a712c84184131c9096c96c220002d1a0a168501611bb13acb1c58827218ca8d630a1d3896480424b6db714841642205437123d00a5d13952675340e2c20429951aa3143a712c8201210630e284b6e421908818cc0002000000000003c48f40e9700c5499d40e2c2f0109c59528d5e0d3cbb6c06a2718813918440946dc43b074b802324cea0716401c8 77 0xb45e0fcf6a152dd24b4da2f07d3da778c29fda6d1783e704b23ec071536442651371a1e7f95e1b1e460bf1b443055620d8e68b0896f0fadaea46c182eb01bb4efd59d2360bed05ddcccd267e91
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b8Ok : Consistent target raw 8 v8b8 := chk8 (tab:=v8b8) (by decide +kernel)
def v8b9d := ne 0x262240ce40d33a930716101c9
def v8b9 := planBranch v8b9d v8b7 v8b8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b9Ok : Consistent target raw 8 v8b9 := br8 (v:=v8b9d) (by decide +kernel) v8b7Ok v8b8Ok
def v8b10 := nd 11 0xbbd265cfb3c47475c6b000 8 0x62cad1782ec4e258612da494603058698843211031980000400000000007891e80d2e04a8ae3a81c584202152aad552a29389602096d28406a1059088138c0002000000000003c08741e970ad5571c58e2c2f010b5556b714e2dc1959b404953084612203836621d87a5c29515c71638b200e4262240ce50f158e1c584201c962cbc150a715d858026e22114c060c6890259ba91eb1d2e04a8b1387161080720705898120382a7162c2100e4ad56bebb1532712e104918132122d00080251a8b1e8703e14a8ae38b1c588272156a716c0c7c9101aa9a4520544e241e0f4bc52a2b902c716101c8 77 0xb5d52606a6b4ae69948da44df1b480abc75d5a6d221ae943ea08b24ad368d5bebab04075dbb80b46a6809ce1360e9948da325926f17f9aba1602d17d88b2efd54a8d79368bc224af6d8eb91969
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b10Ok : Consistent target raw 8 v8b10 := chk8 (tab:=v8b10) (by decide +kernel)
def v8b11 := nd 10 0x2527bd8c4a4c618c00 7 0x9889033943c6e387161080725311206728789d40e2c2100e4a62240ce50ee3a81c584201c94c44819ca1dc71638b0bc039298890339034cea681c5840725311206728699d48e2c2f00e4a62240ce50d33a81c585e01c9 77 0x7a1d4d1adc0a1cdd8fa7c0449237ca6c70d9fd3e00993d87c2cf1d63e9eeb9621c2777436d360f5fe5cfb62a1e01bafa7aac53fcff7900379fd3d520bd4c0c6b13affe9
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b11Ok : Consistent target raw 8 v8b11 := chk8 (tab:=v8b11) (by decide +kernel)
def v8b12d := ne 0x316542bc1762712c84b6924a060b5082c8440a86e247a014b89ab2c4ea071610808
def v8b12 := planBranch v8b12d v8b10 v8b11
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b12Ok : Consistent target raw 8 v8b12 := br8 (v:=v8b12d) (by decide +kernel) v8b10Ok v8b11Ok
def v8b13d := ne 0xab5bb2716eebb0b80242491020d24407c6e247a3f4b852a2b8e30716101c8
def v8b13 := planBranch v8b13d v8b9 v8b12
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b13Ok : Consistent target raw 8 v8b13 := br8 (v:=v8b13d) (by decide +kernel) v8b9Ok v8b12Ok
def v8b14d := ne 0x62cbc151a7168458a2114c205c09a2408267347a0f4ba42226281c584201c8
def v8b14 := planBranch v8b14d v8b6 v8b13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b14Ok : Consistent target raw 8 v8b14 := br8 (v:=v8b14d) (by decide +kernel) v8b6Ok v8b13Ok
def j9 := hybridNode acts v8b14 db30 8
theorem chk9 {tab : MapTree PlanNode} (h : tab.all j9=true) : Consistent target raw 9 tab := hybridLevel (T:=target) (raw:=raw) (k:=8) (db:=db30) (acts:=acts) (prev:=v8b14) (tab:=tab) v8b14Ok db30Ok h
theorem br9 {v l r} (h : j9 v=true) (hl : Consistent target raw 9 l) (hr : Consistent target raw 9 r) : Consistent target raw 9 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=8) (db:=db30) (acts:=acts) (prev:=v8b14) v8b14Ok db30Ok h hl hr
def v9b0 := nd 12 0x80d6af5573ff2a7143000 7 0x1aead55a69c56c9600024806d84144404524c0000003041320093688288dd48f59e9708ddcb1c38b0840390b2daead55809c5ad9a10000026d809241049a2040400031548080da209c3707dd07a5c23b7287163c2100e4271580dd9bbad92c940821000134c30922430000006200a25200da20a13712bd1fa5c23772671838b080e4271580dcdba2d92c940840941134c069220b0000006200a24240da20a137127407afc25772671648b080e43135b2d85632712cdb6db6d94412da4936496db24a21071b01b25220a137123d536cc23772679638b084e42d96cadb5602712ed89249248d89246da9136642242092586e402405a20ad371236a535423772671638d084e435d5aab2138b422c806c04804404524c000040861c04049b4411867347a0f4ba46ee60b1c584201c8 76 0xe91ca51f73357da1e28e91ca50d3d0510b1e28e91ca4e8d71b0f17e28e91ca4117eb5e4c0e28e91ca3c21469b9c4428e91ca3aad01d7f1fd68e91c8c46152d3061e28
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b0Ok : Consistent target raw 9 v9b0 := chk9 (tab:=v9b0) (by decide +kernel)
def v9b1 := nd 12 0x81e6b65734142b6151000 7 0x1aead555a9c5761610400936dc4422114d180840b06025a2410e6e247a0f4b852a2b8e2c71610807258b2f051a9c56c9643099010222a388944229a30108160c26480251a241566e247a074b802224cea0716108072554aa54e2b0143976984c201945c6120496c2042813498488218dc48f41e9708c5499c58e2c2f00e4b1651abc138ad92c90c80000471b6248a20e48c80db404040003042041506e247a014baaffe4cea0716108086e29c5603705aad3cd68a05000b5cac0b6c01b028800018b2d1006d104e1b710ec3d2e11bd9338b1c5900721afad95aaae9389647186e30db7242dc9036d99210db6498246c06c90882b8d470f4381f08ddc99c58e2c41390d7538ac06c0cd8b0430086000524012480400000810cb503012241346e265e0f4b8c6ee4d02c716101c8 77 0x5a2f07cdda4efb873e02c0d430964d70f5e51515dd348aaf97a0ff6b807605683ffbfa72f7ba83a5c56ef3276f3aba8a1d23e919844ec5cc6110e91ca6bda16474ade28
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b1Ok : Consistent target raw 9 v9b1 := chk9 (tab:=v9b1) (by decide +kernel)
def v9b2d := ne 0xd756aad14e2b64b082124036c24a220229260000001820890149b441446a607a0fab862ee54e2c584201c8
def v9b2 := planBranch v9b2d v9b0 v9b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b2Ok : Consistent target raw 9 v9b2 := br9 (v:=v9b2d) (by decide +kernel) v9b0Ok v9b1Ok
def j10 := hybridNode acts v9b2 db30 9
theorem chk10 {tab : MapTree PlanNode} (h : tab.all j10=true) : Consistent target raw 10 tab := hybridLevel (T:=target) (raw:=raw) (k:=9) (db:=db30) (acts:=acts) (prev:=v9b2) (tab:=tab) v9b2Ok db30Ok h
theorem br10 {v l r} (h : j10 v=true) (hl : Consistent target raw 10 l) (hr : Consistent target raw 10 r) : Consistent target raw 10 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=9) (db:=db30) (acts:=acts) (prev:=v9b2) v9b2Ok db30Ok h hl hr
def v10b0 := nd 1 0x0 1 0x35d5aab0138ad92c9088081010009118809230149110110114934408080004086088640090128d10811b891e83d2e11bb9338b1c584201c9 76 0xe91ca3aa13c7773943f
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v10b0Ok : Consistent target raw 10 v10b0 := chk10 (tab:=v10b0) (by decide +kernel)
def rootNode : PlanNode := ⟨[],ps 0x201010402113,codes 11 0 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 11 := root_plan (T:=target) (raw:=raw) (k:=10) (db:=db30) (tab:=v10b0) (acts:=acts) v10b0Ok db30Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t4_5_35223

namespace t4_5_39250
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [32505887,992,31744,1015808,32539681,67650,135300,270600,541200]
def target : W := 39250
def a0 : Anchor := ⟨[6,5,7,8,11,10,12,13,16,15,17,18,1,0,2,3,6,6,6,6,6,6,6,6,6],33013231,t4_4_4697.target,t4_4_4697.raw,[480,15360,491520,32505871,67650,32539681,135300,270600],9,t4_4_4697.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : anchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(1,0),(1,16),(4,0),(6,16),(8,5),(11,16),(12,10),(15,0),(15,16)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 9 1
def ne := planRead words ps 1 9 1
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
def j8 := (symJudge acts v7)
theorem chk8 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 7 j8)=true) : Consistent target raw 8 tab := level_sound (T:=target) (raw:=raw) (k:=7) (db:=db0) (tab:=tab) (next:=j8) (symValid (acts:=acts) v7Ok) db0Ok h
theorem br8 {v l r} (h : stepTest db0 target raw 7 j8 v=true) (hl : Consistent target raw 8 l) (hr : Consistent target raw 8 r) : Consistent target raw 8 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=7) (db:=db0) (next:=j8) (symValid (acts:=acts) v7Ok) db0Ok h hl hr
def v8 : MapTree PlanNode := .nil
theorem v8Ok : Consistent target raw 8 v8 := trivial
def j9 := (symJudge acts v8)
theorem chk9 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 8 j9)=true) : Consistent target raw 9 tab := level_sound (T:=target) (raw:=raw) (k:=8) (db:=db0) (tab:=tab) (next:=j9) (symValid (acts:=acts) v8Ok) db0Ok h
theorem br9 {v l r} (h : stepTest db0 target raw 8 j9 v=true) (hl : Consistent target raw 9 l) (hr : Consistent target raw 9 r) : Consistent target raw 9 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=8) (db:=db0) (next:=j9) (symValid (acts:=acts) v8Ok) db0Ok h hl hr
def v9 : MapTree PlanNode := .nil
theorem v9Ok : Consistent target raw 9 v9 := trivial
def rootNode : PlanNode := ⟨[],ps 0x1ff,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 10 := root_plan (T:=target) (raw:=raw) (k:=9) (db:=db0) (tab:=v9) (acts:=acts) v9Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t4_5_39250

namespace t5_5_18125922
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416]
def target : W := 18125922
def a0 : Anchor := ⟨[21,20,23,24,16,15,18,19,6,5,8,9,1,0,3,4,21,21,21,21,21,21,21,21,21],29197179,t4_4_4970.target,t4_4_4970.raw,[28311552,884736,864,27,2162754,1081377,8651016,17302032],10,t4_4_4970.lower⟩
def a1 : Anchor := ⟨[21,20,22,24,11,10,12,14,6,5,7,9,1,0,2,4,21,21,21,21,21,21,21,21,21],24141559,t4_4_4970.target,t4_4_4970.raw,[24117248,23552,736,23,2099266,1049633,4198532,16794128],10,t4_4_4970.lower⟩
def a2 : Anchor := ⟨[21,20,22,23,24,16,15,17,18,19,11,10,12,13,14,1,0,2,3,4,21,21,21,21,21],33553439,t4_5_39250.target,t4_5_39250.raw,[32505856,1015808,31744,31,2164738,1082369,4329476,8658952,17317904],10,t4_5_39250.lower⟩
def a3 : Anchor := ⟨[10,15,20,5,0,14,19,24,9,4,13,18,23,8,3,12,17,22,7,2,10,10,10,10,10],31389629,t4_5_34959.target,t4_5_34959.raw,[1082401,17318416,8659208,4329604,29696,950272,30408704,928,29],10,t4_5_34959.lower⟩
def a4 : Anchor := ⟨[15,20,5,0,10,16,21,6,1,11,19,24,9,4,14,18,23,8,3,13,15,15,15,15,15],29224827,t4_5_35223.target,t4_5_35223.raw,[1082401,2164802,17318416,8659208,884736,28311552,864,27,27648],11,t4_5_35223.lower⟩
def a5 : Anchor := ⟨[16,15,17,18,11,10,12,13,6,5,7,8,1,0,2,3,16,16,16,16,16,16,16,16,16],507375,t4_4_4970.target,t4_4_4970.raw,[491520,15360,480,15,67650,33825,135300,270600],10,t4_4_4970.lower⟩
def a6 : Anchor := ⟨[10,20,5,0,15,11,21,6,1,16,14,24,9,4,19,12,22,7,2,17,10,10,10,10,10],24895223,t4_5_35223.target,t4_5_35223.raw,[1082401,2164802,17318416,4329604,23552,24117248,736,23,753664],11,t4_5_35223.lower⟩
def a7 : Anchor := ⟨[10,15,5,0,20,11,16,6,1,21,13,18,8,3,23,12,17,7,2,22,10,10,10,10,10],16236015,t4_5_35223.target,t4_5_35223.raw,[1082401,2164802,8659208,4329604,15360,491520,480,15,15728640],11,t4_5_35223.lower⟩
def a8 : Anchor := ⟨[20,21,22,24,10,11,12,14,0,1,2,4,15,16,17,19,20,20,20,20,20,20,20,20,20],24894487,t4_4_4697.target,t4_4_4697.raw,[24117248,23552,23,753664,1082369,2164738,4329476,17317904],9,t4_4_4697.lower⟩
def a9 : Anchor := ⟨[10,15,20,0,13,18,23,3,12,17,22,2,10,10,10,10,10,10,10,10,10,10,10,10,10],14070797,t3_4_295.target,t3_4_295.raw,[1082369,8658952,4329476,13312,425984,13631488,13],7,t3_4_295.lower⟩
def a10 : Anchor := ⟨[10,15,5,20,0,13,18,8,23,3,12,17,7,22,2,10,10,10,10,10,10,10,10,10,10],14071213,t3_5_1103.target,t3_5_1103.raw,[1082401,8659208,4329604,13312,425984,416,13631488,13],8,t3_5_1103.lower⟩
def a11 : Anchor := ⟨[20,22,23,24,15,17,18,19,10,12,13,14,0,2,3,4,20,20,20,20,20,20,20,20,20],31388701,t4_4_857.target,t4_4_857.raw,[30408704,950272,29696,29,1082369,4329476,8658952,17317904],8,t4_4_857.lower⟩
def a12 : Anchor := ⟨[15,20,10,0,19,24,14,4,18,23,13,3,15,15,15,15,15,15,15,15,15,15,15,15,15],27059225,t3_4_295.target,t3_4_295.raw,[1082369,17317904,8658952,819200,26214400,25600,25],7,t3_4_295.lower⟩
def a13 : Anchor := ⟨[20,21,23,24,15,16,18,19,0,1,3,4,10,11,13,14,20,20,20,20,20,20,20,20,20],29223963,t4_4_4697.target,t4_4_4697.raw,[28311552,884736,27,27648,1082369,2164738,8658952,17317904],9,t4_4_4697.lower⟩
def a14 : Anchor := ⟨[10,5,0,15,20,11,6,1,16,21,12,7,2,17,22,10,10,10,10,10,10,10,10,10,10],7576807,t3_5_1243.target,t3_5_1243.raw,[1082401,2164802,4329604,7168,224,7,229376,7340032],9,t3_5_1243.lower⟩
def a15 : Anchor := ⟨[10,20,15,0,14,24,19,4,12,22,17,2,10,10,10,10,10,10,10,10,10,10,10,10,10],22729749,t3_4_295.target,t3_4_295.raw,[1082369,17317904,4329476,21504,22020096,688128,21],7,t3_4_295.lower⟩
def a16 : Anchor := ⟨[15,16,17,18,10,11,12,13,0,1,2,3,20,21,22,23,15,15,15,15,15,15,15,15,15],16235535,t4_4_4697.target,t4_4_4697.raw,[491520,15360,15,15728640,1082369,2164738,4329476,8658952],9,t4_4_4697.lower⟩
def a17 : Anchor := ⟨[15,20,5,10,0,19,24,9,14,4,18,23,8,13,3,15,15,15,15,15,15,15,15,15,15],27060025,t3_5_1103.target,t3_5_1103.raw,[1082401,17318416,8659208,819200,26214400,800,25600,25],8,t3_5_1103.lower⟩
def a18 : Anchor := ⟨[15,20,5,0,19,24,9,4,18,23,8,3,15,15,15,15,15,15,15,15,15,15,15,15,15],27034425,t3_4_295.target,t3_4_295.raw,[1081377,17302032,8651016,819200,26214400,800,25],7,t3_4_295.lower⟩
def a19 : Anchor := ⟨[10,20,5,15,0,14,24,9,19,4,12,22,7,17,2,10,10,10,10,10,10,10,10,10,10],22730421,t3_5_1103.target,t3_5_1103.raw,[1082401,17318416,4329604,21504,22020096,672,688128,21],8,t3_5_1103.lower⟩
def a20 : Anchor := ⟨[10,20,5,0,14,24,9,4,12,22,7,2,10,10,10,10,10,10,10,10,10,10,10,10,10],22042293,t3_4_295.target,t3_4_295.raw,[1049633,16794128,4198532,21504,22020096,672,21],7,t3_4_295.lower⟩
def a21 : Anchor := ⟨[10,15,5,0,13,18,8,3,12,17,7,2,10,10,10,10,10,10,10,10,10,10,10,10,10],439725,t3_4_295.target,t3_4_295.raw,[33825,270600,135300,13312,425984,416,13],7,t3_4_295.lower⟩
def a22 : Anchor := ⟨[15,17,18,10,12,13,0,2,3,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15],439309,t3_3_29.target,t3_3_29.raw,[425984,13312,13,33793,135172,270344],5,t3_3_29.lower⟩
def a23 : Anchor := ⟨[15,5,0,10,20,16,6,1,11,21,18,8,3,13,23,15,15,15,15,15,15,15,15,15,15],11906411,t3_5_1243.target,t3_5_1243.raw,[1082401,2164802,8659208,360448,352,11,11264,11534336],9,t3_5_1243.lower⟩
def a24 : Anchor := ⟨[20,5,0,10,15,21,6,1,11,16,24,9,4,14,19,20,20,20,20,20,20,20,20,20,20],20565619,t3_5_1243.target,t3_5_1243.raw,[1082401,2164802,17318416,19922944,608,19,19456,622592],9,t3_5_1243.lower⟩
def a25 : Anchor := ⟨[11,10,12,6,5,7,1,0,2,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11,11],7399,t3_3_94.target,t3_3_94.raw,[7168,224,7,2114,1057,4228],7,t3_3_94.lower⟩
def a26 : Anchor := ⟨[20,24,22,5,9,7,0,4,2,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20],22020789,t3_3_11.target,t3_3_11.raw,[22020096,672,21,1048609,16777744,4194436],4,t3_3_11.lower⟩
def a27 : Anchor := ⟨[15,18,17,5,8,7,0,3,2,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15],426413,t3_3_11.target,t3_3_11.raw,[425984,416,13,32801,262408,131204],4,t3_3_11.lower⟩
def a28 : Anchor := ⟨[5,6,9,0,1,4,15,16,19,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],623219,t3_3_83.target,t3_3_83.raw,[608,19,622592,32801,65602,524816],5,t3_3_83.lower⟩
def a29 : Anchor := ⟨[5,6,7,0,1,2,20,21,22,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],7340263,t3_3_83.target,t3_3_83.raw,[224,7,7340032,1048609,2097218,4194436],5,t3_3_83.lower⟩
def a30 : Anchor := ⟨[5,6,8,0,1,3,20,21,23,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],11534699,t3_3_83.target,t3_3_83.raw,[352,11,11534336,1048609,2097218,8388872],5,t3_3_83.lower⟩
def a31 : Anchor := ⟨[10,5,0,15,11,6,1,16,12,7,2,17,10,10,10,10,10,10,10,10,10,10,10,10,10],236775,t3_4_363.target,t3_4_363.raw,[33825,67650,135300,7168,224,7,229376],8,t3_4_363.lower⟩
def a32 : Anchor := ⟨[15,18,19,10,13,14,0,3,4,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15],844825,t3_3_11.target,t3_3_11.raw,[819200,25600,25,33793,270344,540688],4,t3_3_11.lower⟩
def a33 : Anchor := ⟨[5,0,10,15,6,1,11,16,9,4,14,19,5,5,5,5,5,5,5,5,5,5,5,5,5],642675,t3_4_61.target,t3_4_61.raw,[33825,67650,541200,608,19,19456,622592],6,t3_4_61.lower⟩
def a34 : Anchor := ⟨[10,12,14,15,17,19,0,2,4,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],709653,t3_3_11.target,t3_3_11.raw,[21504,688128,21,33793,135172,540688],4,t3_3_11.lower⟩
def a35 : Anchor := ⟨[20,24,23,10,14,13,0,4,3,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20],26240025,t3_3_11.target,t3_3_11.raw,[26214400,25600,25,1049601,16793616,8396808],4,t3_3_11.lower⟩
def a36 : Anchor := ⟨[20,5,15,0,24,9,19,4,22,7,17,2,20,20,20,20,20,20,20,20,20,20,20,20,20],22708917,t3_4_23.target,t3_4_23.raw,[1081377,17302032,4325508,22020096,672,688128,21],5,t3_4_23.lower⟩
def a37 : Anchor := ⟨[10,5,15,0,12,7,17,2,14,9,19,4,10,10,10,10,10,10,10,10,10,10,10,10,10],710325,t3_4_23.target,t3_4_23.raw,[33825,135300,541200,21504,672,688128,21],5,t3_4_23.lower⟩
def a38 : Anchor := ⟨[20,24,23,5,9,8,0,4,3,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20],26215225,t3_3_11.target,t3_3_11.raw,[26214400,800,25,1048609,16777744,8388872],4,t3_3_11.lower⟩
def a39 : Anchor := ⟨[16,15,18,6,5,8,1,0,3,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16],360811,t3_3_94.target,t3_3_94.raw,[360448,352,11,65602,32801,262408],7,t3_3_94.lower⟩
def a40 : Anchor := ⟨[10,12,14,5,7,9,0,2,4,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],22197,t3_3_11.target,t3_3_11.raw,[21504,672,21,1057,4228,16912],4,t3_3_11.lower⟩
def a41 : Anchor := ⟨[15,18,19,5,8,9,0,3,4,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15],820025,t3_3_11.target,t3_3_11.raw,[819200,800,25,32801,262408,524816],4,t3_3_11.lower⟩
def anchors : Array Anchor := #[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31,a32,a33,a34,a35,a36,a37,a38,a39,a40,a41,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : anchorsPass target anchors 6=true := by decide +kernel
def pd := poolChunk target anchors 6
def pe := poolRead target anchors 6
def db0 := pd 0 53 32 0x38e904839858000030a80462b040000041e6150e0000020708283000000001c524000000001039080024120e6158a00080a0f30ec700031504881618004a272440b180024f20e6158200082a09304c300041504841619c748241cc2c050490141e61e0c82480a0f18304000505078816200018a81ce3b0c000001827350c0000010738a85000825008c560000000814e2a0c0010141e61d880012090730ac0000001008c540800000000e190c0000040e315020000020718a8000000000000018000000000000800000000314820000000018a40
theorem db0Ok : poolDBValid target db0 := packed_db_ok rootsOk 0 53 32 _
def db1 := pd 33 53 32 0x592414e49cd83800000000c492c0000041220506000000c338e83000000839014080041241c80b000018520e61580001439c739ac7000000c29cd4300038e724e6b1000000000714860000014318a81000614e38c56000000000062914000000007348e000001c739a86000000e39cd420000000000002c0020b182735880000020718a85000000001432500000081cc120c0000040e50510505289c92870441282c609cd820000000000002400000306715100000014340e82000904839016080038e304e6b194094938e4060071d04a0118b00
theorem db1Ok : poolDBValid target db1 := packed_db_ok rootsOk 33 53 32 _
def db2 := MapTree.node 32 (pe 0x82480a0f30f04).1 db0 db1
theorem db2Ok : poolDBValid target db2 := ⟨readPass rootsOk 0x82480a0f30f04,db0Ok,db1Ok⟩
def db3 := pd 66 53 32 0x824c29c76180030e41cc2b000020920e40d800010594539ac40000000014125acd412614e6c1c001cb48a7358c000001c318a81000000e49c54180041251462b000000000060496001449c939ac7000000c49cd4200000071ce3a0c0000038e31502000001c318a80000a1d079856380041683ca1b10001c741e61d88000c2a0d18ac138e93c839858020920a724e6c1000000000724960000008338a83000000001412400000000080908e3a4f38e3160271d2790730b01000314619c76180030a71c62b040018520e61582000e39c939ac6
theorem db3Ok : poolDBValid target db3 := packed_db_ok rootsOk 66 53 32 _
def db4 := pd 99 53 32 0x71d0498561800412824a1b0c0000038e3150a000001c33868d00000101a034100048e41cc0b000020520e70d80000e594739ac40000008398540800000724e6a180000020e60500000001893028859a71d0798583acd41283ca1c1d2698741e2060883482a4539b0600082c419c56180000070ca3a200000038640d040000000020a4f000924a18c562800312414a4b38002473126059a00102989386cd000824a28c56280041251462b040020540a51d9a00122a4520ac2000000a38c346000000814c0a2c0000038670d16834c4a4539b04
theorem db4Ok : poolDBValid target db4 := packed_db_ok rootsOk 99 53 32 _
def db5 := MapTree.node 98 (pe 0x102a0518ac0).1 db3 db4
theorem db5Ok : poolDBValid target db5 := ⟨readPass rootsOk 0x102a0518ac0,db3Ok,db4Ok⟩
def db6 := MapTree.node 65 (pe 0xe3a0f182c4).1 db2 db5
theorem db6Ok : poolDBValid target db6 := ⟨readPass rootsOk 0xe3a0f182c4,db2Ok,db5Ok⟩
def db7 := pd 132 53 32 0x414819cd6200000083c40a180000041a3150271d249cd18b01412825078c1831c749273462c000024718630586b248290339b07000615038c56080038e71ce6b1904a0941e306088250490339b04000a1c619cd6380000081440a0c0020b41e205880012790730ac000093ce38c56000000030ce6a1800105392735880000010738a81000000839c54000051283cc3b1c000004126150600105a0f102c600093ce38c56080040a83462b000020941210586000e58c339ac4000824419c761800000000c09340000000070484000001472928e
theorem db7Ok : poolDBValid target db7 := packed_db_ok rootsOk 132 53 32 _
def db8 := pd 165 53 32 0x28e804839038024129251440c152790131630e1c92d2098520d03482524a294480a4b48261460c0c002892027358e0000020330e82000000e08c540800000304e6a1000000402315000000000039a46000000001cd2200000083cc2a180000041e6150800104a0f286c600071d079856300041283ca1b10001c741e615880000000028e50000924839016080030a41ce2b040024920e40580000c290738ac0000001229cd4380038e71ce6b100018540e315800000000000010000000e39cd4380041683c40b1c0024f20e6158a001279c718ac5
theorem db8Ok : poolDBValid target db8 := packed_db_ok rootsOk 165 53 32 _
def db9 := MapTree.node 164 (pe 0x1279cd18ac0).1 db7 db8
theorem db9Ok : poolDBValid target db9 := ⟨readPass rootsOk 0x1279cd18ac0,db7Ok,db8Ok⟩
def db10 := pd 198 64 32 0x14718691000000c4905316d100092ce3a0b20d0300092ce3a0b1830300091d2390728900000904a48c12070000000102a09206c200000100907206c0000000001c938282000b050490139b0700000121a0930ac300000100907288c5000001209c7182c3000001249c118ac50009054490139b07000000829c118ac100000100907102c5000001068c1292ce00092d21a092870300000100907288c100091c819073870000092d2098538f0300091c80a0518b0000000081907302c0000001209c738ec3000000809c318ac060293480a0f28747000001209c9288c3000a04a494328905000001209c9102c3000a04a49431070500092d2090720305
theorem db10Ok : poolDBValid target db10 := packed_db_ok rootsOk 198 64 32 _
def db11 := pd 231 64 32 0x1c72868a0000010598338ad0000000001c92888300000105883288c300000105883102c3000605289451030400091d47a0920702000a450090720700000000001c91028300000120907202c50000008098b186ce000000001c528a8a000000001c528a930000010498520cc300000100907206c500000100907206c100000104985182c3000b250594738302000a1d0594740702000a1d439c920b02000000c39c118ac0000000a0a0f206c400000125945302c2000b3480a0f2870700000105a07282d00000000000020a540000000000020a53000000001473169300000105a0d288c300000105a0d102c300000102907288c161e505289c128747
theorem db11Ok : poolDBValid target db11 := packed_db_ok rootsOk 231 64 32 _
def db12 := MapTree.node 230 (pe 0x14718692).1 db10 db11
theorem db12Ok : poolDBValid target db12 := ⟨readPass rootsOk 0x14718692,db10Ok,db11Ok⟩
def db13 := MapTree.node 197 (pe 0x502b3480a0f28747).1 db9 db12
theorem db13Ok : poolDBValid target db13 := ⟨readPass rootsOk 0x502b3480a0f28747,db9Ok,db12Ok⟩
def db14 := MapTree.node 131 (pe 0x2053028d).1 db6 db13
theorem db14Ok : poolDBValid target db14 := ⟨readPass rootsOk 0x2053028d,db6Ok,db13Ok⟩
def db15 := pd 264 53 32 0x93ce08c56280051e834c3b080000018660906000000c308283000414818416180020a40cc130d0490141e3060c71d45a0d3170238e9048398b80800000000209280025118660986000000831028a526414819828194130a80462c040018549272d8471d2090731700000001008c54280000082505a0800105202735880000024d38e8200093ce08c560000000824c2a400020910630586000a0a0f102c6000915269876100049e70462b040000038e30506000000c12928e000000e08c54280050e724e0b080024539280d8400122a4530ec2
theorem db15Ok : poolDBValid target db15 := packed_db_ok rootsOk 264 53 32 _
def db16 := pd 297 53 32 0xe49cb41800402614e6b100020148a7358e0000000039a43000000c29cd4200000050c62a00000000006088600080a0f286c6000405079436200048241c80b00000004924050400000000000150000000000005000000000c59280000041e60906505289c128706282944e09438200000041ca22140000041e10506a04a48c12030128a9048390180a8129230480c00a2a4120e40600904e38c139b06282615008c58024138e304e6c10001c718273588000c2a0118ac00000000004121800000304e6a1c0000010620506000628c3182c3
theorem db16Ok : poolDBValid target db16 := packed_db_ok rootsOk 297 53 32 _
def db17 := MapTree.node 296 (pe 0xa0a0f102c7).1 db15 db16
theorem db17Ok : poolDBValid target db17 := ⟨readPass rootsOk 0xa0a0f102c7,db15Ok,db16Ok⟩
def db18 := pd 330 64 32 0x8294518ac0000000c3907102c500000106905292ce49eb25289c120b4449e91543a0f20b44000000c3907288c149e904c4a4539b4400000104a01286c3000904e5a4539b060000000020130e830000014598539ac70000000014518a80000001289c1286c6000001289c1286c4000000000c3182830000000000010243000000a48c1202c100000081907202c10000008094318ac1000000a48c1202c000000081907202c00000010098539ac60000008094318ac0000000001c928290000b350098539b070000008094518ac049e72d00a4539b44000000001c72868300000104985392c3000000a48c1206c000000081907206c000083500a4539b06
theorem db18Ok : poolDBValid target db18 := packed_db_ok rootsOk 330 64 32 _
def db19 := pd 363 53 32 0x839014000050e83ca3b180028b41e50d8e000c3a0f102c4000000c19c94580000072420a0c0020549a40d840012794518ac048ea3d069038129141e51462c016690530a7360e00102945396c2000815069036100041e51462b00000002863150a000001052928e396a1d079478220d50e83c82c100000028a3150a0000014518a8150ea1ca398b8128750e73482c080028728e7058400122947406c20000008390340000000514e6a100000028a60504b050598539b0748aa1d079478300030a41ca23140018520e20d8a0010494318ac5
theorem db19Ok : poolDBValid target db19 := packed_db_ok rootsOk 363 53 32 _
def db20 := MapTree.node 362 (pe 0x9054598539b07).1 db18 db19
theorem db20Ok : poolDBValid target db20 := ⟨readPass rootsOk 0x9054598539b07,db18Ok,db19Ok⟩
def db21 := MapTree.node 329 (pe 0x30e43).1 db17 db20
theorem db21Ok : poolDBValid target db21 := ⟨readPass rootsOk 0x30e43,db17Ok,db20Ok⟩
def db22 := pd 396 53 32 0x944e09476200040683ca3b100024138e105860000010710285000000e59494720d4a270482c1106a0341e41608000001072888141a804a39cd8200000030c62a040020148e7358e0010098939ac4000001009854180000091ce6a1c00000000614860000020f28686000001079434200038e30ce6b18001c7186735880000014341682000615068c56000000082cc4a2d0490520673608000c2a4d396c238e93ce68c5809c749e73462c00001c741e3058c000001cb2928b0006150698b6100030a73462b04001c7206735880000014339682
theorem db22Ok : poolDBValid target db22 := packed_db_ok rootsOk 396 53 32 _
def db23 := pd 429 42 32 0x81ca3a000000028e42000000a39040000028e4000000000004000000000049e73462b1462903102c300083c40a1c0020d18a85000934e5a080020f1028400030ce6a10000004164200083462a000020f28e8400070ce4a2c001c70828300080d05a0904903082c348a934c5b09279cd18ac100083c60a194490339ac700080cc5a08001cd18a81000000a4938c4a0f28ec439683c82b100018530a8348a914c5b080024538282
theorem db23Ok : poolDBValid target db23 := packed_db_ok rootsOk 429 42 32 _
def db24 := MapTree.node 428 (pe 0x1409c739ac7).1 db22 db23
theorem db24Ok : poolDBValid target db24 := ⟨readPass rootsOk 0x1409c739ac7,db22Ok,db23Ok⟩
def db25 := pd 462 53 32 0x38e824c49c5801c7492624c2c0104a093927060871d249c728f00000615039476080000071ce0a180000040e51d0a0010498938ac0000924c49856000000051ca0a2164a0b4066160e000001472828d592825019878380038e80cc3b180000030a5152a0000018920a9038e904c4985809c7482624c2c0000000306415100000018320a8d000000a19474100041262480b040018531261582000e39c9382c6000824c4901602c9412724e0c1c0018531261580000e39c9382c4000614e39476000030a71ca3b040020939270588001249c728ec0
theorem db25Ok : poolDBValid target db25 := packed_db_ok rootsOk 462 53 32 _
def db26 := pd 495 53 32 0x1019854380041680cc2b100020940661d880000020738683000000e39c1438000000008294000000000414900010498938ac5000924c49856280049271ca3b14002093927058e0000024128e820008250094760800482624c2b040024338e51d8200104a0128ec0000904c49856000048671ca3b0000000312715020000018920282000a1d0198563a4b41680ca1c1104a0b4066160882504a0330f04000000001432a9c749271ca3c04e3a4931261602825049c93830638e924e09478000049262480b040018531271582000e39c7382c6
theorem db26Ok : poolDBValid target db26 := packed_db_ok rootsOk 495 53 32 _
def db27 := MapTree.node 494 (pe 0xa2d0498920300).1 db25 db26
theorem db27Ok : poolDBValid target db27 := ⟨readPass rootsOk 0xa2d0498920300,db25Ok,db26Ok⟩
def db28 := MapTree.node 461 (pe 0x20728e81).1 db24 db27
theorem db28Ok : poolDBValid target db28 := ⟨readPass rootsOk 0x20728e81,db24Ok,db27Ok⟩
def db29 := MapTree.node 395 (pe 0xc29cd18ac0).1 db21 db28
theorem db29Ok : poolDBValid target db29 := ⟨readPass rootsOk 0xc29cd18ac0,db21Ok,db28Ok⟩
def db30 := MapTree.node 263 (pe 0x10139a86).1 db14 db29
theorem db30Ok : poolDBValid target db30 := ⟨readPass rootsOk 0x10139a86,db14Ok,db29Ok⟩
def db31 := pd 528 53 32 0x4050190663800482624c2b140028340251d84001219c128ec000000101944439c7486704a3c08e3a4938251e02001438c1382c759240c809c18394130a81ca3c0504a0920270608000819c9382c40000010094740800000624e2a000020b40650d88000e3a0330ec441240ce49c18200030a904a3b080018540251d8271d219c728f0038e90ce0947802c920280c8341d649033927060e000c2a0128ec2000614e09476000000062480a04002874065118e0000018538286000a1ce39c16380000050ca3a040000000051c8a000001c738284
theorem db31Ok : poolDBValid target db31 := packed_db_ok rootsOk 528 53 32 _
def db32 := pd 561 53 32 0x72c609016000020662480b000010128651d8000100985382c4000000c29c14200000050ca3a00000000007048c0000000038244000001019854300000080cc2a100020940650d8c000e3a0330ac6000825019436200038e80cc2b100024931240580000c298938ac0000805229c163800000914e0a1d25a4538250e0c92d229c128704000000000000b28b39630480c04a2a4931240602904e39c73830651672c609018014549262480c00a098540e51e00904e39c73830400071ce39c16200030a81ca3b00000000007048e001219c728ec5
theorem db32Ok : poolDBValid target db32 := packed_db_ok rootsOk 561 53 32 _
def db33 := MapTree.node 560 (pe 0x104a0128ec5).1 db31 db32
theorem db33Ok : poolDBValid target db33 := ⟨readPass rootsOk 0x104a0128ec5,db31Ok,db32Ok⟩
def db34 := pd 594 53 32 0x615009476000028280ca1b100004128651d82204c2a0128f0100071c609c16300028e304a0b6000000000104aa50ca0a032870441250c609c18200048262480b0541a013124060071d01a0128f0038ea0d0094781209206404e0c10e3a4338251e02001238c1282d759250c609c18380048e304a0b38000001062052a000e3901382c6000804c49016080000040c40a0c0018538251d8200100989202c000071c809c16200000062480a000024538250d8c001229c1286c4000a1d018416380039630480b04001033124058200100985382c6
theorem db34Ok : poolDBValid target db34 := packed_db_ok rootsOk 594 53 32 _
def db35 := pd 627 53 32 0x90ce094760800000304e0a1c001431827058800101a0128ec00000010094742800206404e0b10000001827050c000000c138284000001009474000000080ca1a180000040650d0800143a03280c7000104c490160800082614e0b18002874064018e00020989202c0000104a194760000082614e0b10000000006048600080a03286c6000405019436200018a914e0b1ca284130a7060c5142098538304106904c49018088138e304e0c1841a4131240600204c2a0128f0010271c609c18200000051ca3a40000003861050600120989202c0
theorem db35Ok : poolDBValid target db35 := packed_db_ok rootsOk 627 53 32 _
def db36 := MapTree.node 626 (pe 0xe38c1382c4).1 db34 db35
theorem db36Ok : poolDBValid target db36 := ⟨readPass rootsOk 0xe38c1382c4,db34Ok,db35Ok⟩
def db37 := MapTree.node 593 (pe 0x8094328ec1).1 db33 db36
theorem db37Ok : poolDBValid target db37 := ⟨readPass rootsOk 0x8094328ec1,db33Ok,db36Ok⟩
def db38 := pd 660 64 32 0x51d0594538304000a450494528f000000010294528ec261e92d228412874761e92c41a032874700000105a07282c361e92c409853834700092ce094528f0000092ce59812070000092ce198920700000000001c328e810000012494328ec5000b350498538307000000c4905282ce00091d2398920b0d00092ce390339303592b24a09cd20b4200000102a0520cc00000010494528ec50000010494528ec1000a1d4394728f0200092ce3a092030300000102a0528ec0000000c398930ac000000104989206c000000105945382c40000010494528ec00000000018938284000000001c328e80000000001c728e8100000101a0128ec5000001219c128ec5
theorem db38Ok : poolDBValid target db38 := packed_db_ok rootsOk 660 64 32 _
def db39 := pd 693 64 32 0x1449c9384c7000000001c728e8500000122a4528ec200000123989302c000000102989386c0000000e5947382c40000000018930a81000000001c9382860000000018930280000001449c9382c7000a2cc298928905000b34e3a0330b070000000000018859000b3504a03287070000010298920ac861e3052198530b47000001058c3396c300091ce0a092070261e305209c728747000804a09c720700000804a194530b00000000001c320c8100000102a0d20cc100000000147082930000000008328a9100000082a05282d800000102a0d28ec100091d2698920b0800091d4794528f020000000014708294000934c3a0310304000a44c398930b00
theorem db39Ok : poolDBValid target db39 := packed_db_ok rootsOk 693 64 32 _
def db40 := MapTree.node 692 (pe 0xa450498920700).1 db38 db39
theorem db40Ok : poolDBValid target db40 := ⟨readPass rootsOk 0xa450498920700,db38Ok,db39Ok⟩
def db41 := pd 726 53 32 0x82d018816200049e624c2b000010539270588001279c728ec00000010694740800412624a23140028940661d8e0000000028a530009148098b610000000000006c00000000000340010490338ec3000814c08c560000396104e6b100000028e105220000008328a93000315049856180048a934a3b080020b4062058c0012798930ac1000414e49c16300049e624c0b00001cb40620588000e58c3382c4000815069476000049e71ca3b040000040651d04000001472828e59682c401cd83a8750e404c5c09259c720671e0691d2398118b00
theorem db41Ok : poolDBValid target db41 := packed_db_ok rootsOk 726 53 32 _
def db42 := pd 759 53 32 0x93ce39476280041680c40b1c001053927058e505229034010400040ce49c163000486734a3b000010320670588001229c9102c700082c609c16300000020ca2a280028131272d84000e5a0d30ac500083d009476000020280c60b100024131262d80000002031028600072d059056800048e30ca0b5c0000041a51d0a0000018510291496515019438220928a80cc2c10e39c149272e04000c2a0d28ec238e924e694780a0941280c60c1904a092067060ca2d079892030038e83cc49c58020941280c60c1104a092067060871d249cd28f00
theorem db42Ok : poolDBValid target db42 := packed_db_ok rootsOk 759 53 32 _
def db43 := MapTree.node 758 (pe 0xc338286).1 db41 db42
theorem db43Ok : poolDBValid target db43 := ⟨readPass rootsOk 0xc338286,db41Ok,db42Ok⟩
def db44 := MapTree.node 725 (pe 0x834c484139b04).1 db40 db43
theorem db44Ok : poolDBValid target db44 := ⟨readPass rootsOk 0x834c484139b04,db40Ok,db43Ok⟩
def db45 := MapTree.node 659 (pe 0x101a0128ec1).1 db37 db44
theorem db45Ok : poolDBValid target db45 := ⟨readPass rootsOk 0x101a0128ec1,db37Ok,db44Ok⟩
def db46 := pd 792 53 32 0x4050198763a09412404e0c18001cb402415a0835219c120b1000082c609c16200020280cc3b10000000007088e0000020340087000a1c209cd6380030a934a3b08000000827350e000e090138ac5000824401cd6380048a30cc3b1c0010140661d8c000001c73848700082c609c163947416200e6c1c001053927098e000a2a03102c4000415018c16200049e734a3b000000041a4190a71ce090138b010007350690662a0130a81ca3c040024f39a4198ab24a28c138307592414809c18380020a80cc3b100028f30271d8400082a03400c6
theorem db46Ok : poolDBValid target db46 := packed_db_ok rootsOk 792 53 32 _
def db47 := pd 825 53 32 0x1038c141800000624a2214000000004188a0000018b20c8549691420943830c541280ca1c1925a4508250e0831504a0328704000000e19c341a8b39660480c0502a4931240602a2ce59812030040a924c4901800c138e71ce0c190098540e51e00304e39c7383040000000014328800000000a194c000003023150a0000008339a83000614c0a0761209102804c2c18e39c12027160082440a0130b04000000401cd4380000060503a08001c12027158200040a0130ac6000704809c560000102804c2b100000010670d06000628c3380c3
theorem db47Ok : poolDBValid target db47 := packed_db_ok rootsOk 825 53 32 _
def db48 := MapTree.node 824 (pe 0x80a03400c6).1 db46 db47
theorem db48Ok : poolDBValid target db48 := ⟨readPass rootsOk 0x80a03400c6,db46Ok,db47Ok⟩
def db49 := pd 858 64 32 0x102a0520acd00000144a0320cc700000105a07082c3000b05049c938307602935049853834700082480a0330f04000000c2989416c2000824829c938304000000c2a0d28ec100071d279c728f0000071d279c728f0100071d219c728f01000b25228c320d0700071d409893970200071d2098931700000000e3a03182c4000b24829c938307000000c2989396c2000000c29cd28ec0000000e59c738ac5000000e5a0730ac5000001229c730ec7000001229c9288c7000001229c720cc700000105a03288c700000104a0320cc70000000020720c85000b25058c138307000b2482a0320d07000001249c720cc500000062a07182c300071d2798930b01
theorem db49Ok : poolDBValid target db49 := packed_db_ok rootsOk 858 64 32 _
def db50 := pd 891 64 32 0x1c9282830000000014328e85000000001052828e00072d43a0328f0400083543a0320b0400000080983186ce00000100989206c500000100989206c1592b250098920b420000000014528e850000000014528e81000b2cc390138307000000001c51028a000000001c51029300000082905282ce0000010794528ec50000010794528ec1592b250794728f4200092ce39431830349e72c62a453834400000104985202c3000834c4a453830400000000189206800000000014538284000b050598538307000000c2989288c500000145985382c7000000e5a45382c60000000014528e80000001228c320cc700000123903102c30000000018941682
theorem db50Ok : poolDBValid target db50 := packed_db_ok rootsOk 891 64 32 _
def db51 := MapTree.node 890 (pe 0x1c320a8d).1 db49 db50
theorem db51Ok : poolDBValid target db51 := ⟨readPass rootsOk 0x1c320a8d,db49Ok,db50Ok⟩
def db52 := MapTree.node 857 (pe 0x71d2798930b00).1 db48 db51
theorem db52Ok : poolDBValid target db52 := ⟨readPass rootsOk 0x71d2798930b00,db48Ok,db51Ok⟩
def db53 := pd 924 64 32 0xa44c39c128f00000001058c3082c3512b452098920742000a450098920700000000c3a03102c400000127989206c000000082945382c40000012794528ec000083482a4538306000b34e38c13830700061cc3a0310304000000001c70828a000b34e3a0310307000b3482a032870700000082905282d70000012794328ec5000000c3a03182c400000107989206c0000000a2945382c4000b34829853830700091d2794528f020000010794528ec0000b34e3a0340107000b352284128707000b3441a032870761e5052284128747000904e59812070000000105983102c3000b344098538307000000e094528ec0000000e5981206c0000000e1989206c0
theorem db53Ok : poolDBValid target db53 := packed_db_ok rootsOk 924 64 32 _
def db54 := pd 957 53 32 0x38e83d009478020920280c60c10e3a4131262e0282480a0318306000614e69476080038e80c60b18001c72067058cb24819033830700083cc49016000050e30ce0b1c001c72067058800143a0328ec659a71d019448380030a624a03140028b40650d8e0010194528ec000050ca29c16200030e704a3b000014140640d88b3480a032870748e904c49038100040262481b00a3a8740651e0c83543a031030600090ca194762acd206614e0c1cc19874062060851ca194538304000414c19c36c00020260c61b5c002413124058a51ca0a0320704
theorem db54Ok : poolDBValid target db54 := packed_db_ok rootsOk 957 53 32 _
def db55 := MapTree.node 956 (pe 0x6052294510304).1 db53 db54
theorem db55Ok : poolDBValid target db55 := ⟨readPass rootsOk 0x6052294510304,db53Ok,db54Ok⟩
def db56 := pd 990 53 32 0x72cc09016080038662480b04001cb30240580000e1989202c0000204c29c16300038250ca3b000008130a70588000a38c3282d8000415019436300020a80ca1b10e3a4f38251e0271d279c128f00412414809c18200049e62480b04001c74062058c00127989202c000071d018816200038e30ce0b18001c718670588000c2a0d28ec0402615009478080038250ca3b0504905406306088248290338304592414819c18380050e80c40b1c0014540650d88824819033830400091cc18816b800000624e5a14a0a4520650e08824a28c138304
theorem db56Ok : poolDBValid target db56 := packed_db_ok rootsOk 990 53 32 _
def db57 := pd 1023 53 32 0xa24819c16380048a734a3b08000000005049c000c4a0328ec400072d0190562000000304a0a380000038251d0a000001c128e8150ea1ce09478100000091ce121c002892027058e00144903384c7000000619414700038e40cc2b0c0020920650d86000001cd28e85000000e694740a8750e734a3c080028138e7058e0000024738287000914209436300010680ca1b180024508250d8800041a03286c428291420943830c520280ca1c18a0a4508250e0831480a032870440a904c490180a0548262480c00609c71827060c804c2a0128f00
theorem db57Ok : poolDBValid target db57 := packed_db_ok rootsOk 1023 53 32 _
def db58 := MapTree.node 1022 (pe 0x304e38c138304).1 db56 db57
theorem db58Ok : poolDBValid target db58 := ⟨readPass rootsOk 0x304e38c138304,db56Ok,db57Ok⟩
def db59 := MapTree.node 989 (pe 0xa04e59cd20300).1 db55 db58
theorem db59Ok : poolDBValid target db59 := ⟨readPass rootsOk 0xa04e59cd20300,db55Ok,db58Ok⟩
def db60 := MapTree.node 923 (pe 0x83462a4538306).1 db52 db59
theorem db60Ok : poolDBValid target db60 := ⟨readPass rootsOk 0x83462a4538306,db52Ok,db59Ok⟩
def db61 := MapTree.node 791 (pe 0x24d28e82).1 db45 db60
theorem db61Ok : poolDBValid target db61 := ⟨readPass rootsOk 0x24d28e82,db45Ok,db60Ok⟩
def db62 := MapTree.node 527 (pe 0x18938a85).1 db30 db61
theorem db62Ok : poolDBValid target db62 := ⟨readPass rootsOk 0x18938a85,db30Ok,db61Ok⟩
def db63 := pd 1056 53 32 0x914618c163800396834c5b14000001867090e00082903382c4000000619c14380041e804a3b14001014063058e00120989316c500083d009476080020280c60b180024131262d820000020310287000514609c16200000080c40a1000000186705080000020d28e800000010194742000000404e0a180024538251d8400082a0328ec4000000419854180018a40cc2b0c001052027058c000a0a03102c650ea3ce09478100049e704a3b04001454062058c00082a03182c600093ce69476080051280c60b1c00000206615060000020318286
theorem db63Ok : poolDBValid target db63 := packed_db_ok rootsOk 1056 53 32 _
def db64 := pd 1089 42 32 0x71c20a18002073848700071d00219249c128ec000081c8021d2498130ec0412104e3b10001c938a850000002094c001c738e87000934c3a09249c128ec5492604c3b1504901382c700061440a28829c9082c449e604c3b04002091028600030ce3a180020730e8500072440a10000c330e84000834c2a000020d30e81000000c29180000038e45000724e2a00001c738e8400081cc3a000000038a41000000e39040000038e40
theorem db64Ok : poolDBValid target db64 := packed_db_ok rootsOk 1089 42 32 _
def db65 := MapTree.node 1088 (pe 0x122903102c7).1 db63 db64
theorem db65Ok : poolDBValid target db65 := ⟨readPass rootsOk 0x122903102c7,db63Ok,db64Ok⟩
def db66 := pd 1122 42 32 0x71ce2a000018528a8a00081ca0a340020730a8500060ce2a35259c7202c130a71ce3b04e3a0730ec649671c80b00c29c738ec038e81cc3b10c2a0930ac030a824c2b04001c730e8400081cc2a000020730e81000824c2a100000038a4700061ce3a1441a0930ac400081c20a1c002073048700070ce2a1c0020728087000604e2a050598138ac0386724e2b00409c738ec4000000e3908002074008700081cc021c0018138e85
theorem db66Ok : poolDBValid target db66 := packed_db_ok rootsOk 1122 42 32 _
def db67 := pd 1155 42 32 0x30cc3a04000c13028000091ce3a1c0000020a4c000000c39040000030240000000000140000038a46000000e29100000038a5000072505a08000000824c492724a1b10e39c938ac4000000e2914e3a07182c450e30c8331c000000824930a83503b08c2a09316c000082480a040024528887000614e2a180014338e810000000003c0020930a87000000c29400000030a48000000c3908000000000c000724e2a040020928887
theorem db67Ok : poolDBValid target db67 := packed_db_ok rootsOk 1155 42 32 _
def db68 := MapTree.node 1154 (pe 0x1c738e86).1 db66 db67
theorem db68Ok : poolDBValid target db68 := ⟨readPass rootsOk 0x1c738e86,db66Ok,db67Ok⟩
def db69 := MapTree.node 1121 (pe 0x104901382c4).1 db65 db68
theorem db69Ok : poolDBValid target db69 := ⟨readPass rootsOk 0x104901382c4,db65Ok,db68Ok⟩
def db70 := pd 1188 53 32 0xf000000724a2214000003922050a00144a09288c7000000e594547000512824c131c00000392511020000000028a59000814609c36000051681ca1b1d60a0b40e50e0e0000000030a4a000000e0945452cd492614c141c000000000003a00125943288c500092ca188362acd4926148341c002094124058a00105945102c559692ca29448380041a61c61b380000000060ca6000001c12869359692ca298283800000000000700020b28a51182000001871829950ea1ca39878124151681ca1c1c0020528a71d84000829c9206c0
theorem db70Ok : poolDBValid target db70 := packed_db_ok rootsOk 1188 53 32 _
def db71 := pd 1221 64 32 0x512a242010720b400000000010520a8c00092ce3a0120d03592b24201c920b42000000001c920685000000001871869f00000105945380c500051d2594541706000b2d2594520107000000001871868e00051d2594540106000000001c920681000b2d25945301070000000020730697000b2d25945401070000000020730698000b2d2594528107000000001c3386800000000014530e800000000020920684000000e5a45384c6000000e5a45082c6000000001c328881000b35249c128707000834c4a4538504000834c4a450830400000102a05288c0000001058c1206c0000000001c9206800000000000028e44000001409c738ec7000000000003064a
theorem db71Ok : poolDBValid target db71 := packed_db_ok rootsOk 1221 64 32 _
def db72 := MapTree.node 1220 (pe 0x1c12868a).1 db70 db71
theorem db72Ok : poolDBValid target db72 := ⟨readPass rootsOk 0x1c12868a,db70Ok,db71Ok⟩
def db73 := pd 1254 64 32 0x125945102c40000012794530ec000000082a09206c4000001279c9206c0000b344198538b07000a44e194530f00000000001470828f000b3440a0728707000000e09c9206c0000000e194530ec0000b352498530107000000002073068e000b352498540107000b352484128707000b35249852010700000105981206c00000000000030241000000002092028500000101987186ce000000001013069300000105945284c100000020187186ce000000201c9206c5000000201c9206c10000000010520a9161a200a0a0320747512a242018929340100904e598120745100904e59812074100091d2398120d000000000010520a92100904a48c120745
theorem db73Ok : poolDBValid target db73 := packed_db_ok rootsOk 1254 64 32 _
def db74 := pd 1287 75 32 0x16584041240e0e0000000000071c8320da7880302944e0903c3800000000000c01868f00000000141100415980000000000000000081a7880302944e0903c200000091c2010720b00000200c0a5138240e8cd3c401814a270481e19a4880302944e0903c30000000000014728e8c00000000000000414a4000000004128048330c000000000000010528800000a1c201c920b0200000166a4930a5020e000000004965150031000000000714e490360000000000e2a09206c400000000000000104a20000000000030ce1a600000008092ca288183000000a44201c92070100000000000106415220004028139660480d1400000000000a38414600000061d45a0728707000000c3a4930a8020e0000020749e72481c000000030e924c2a098380000081d2594510304
theorem db74Ok : poolDBValid target db74 := packed_db_ok rootsOk 1287 75 32 _
def db75 := MapTree.node 1286 (pe 0x1c339681).1 db73 db74
theorem db75Ok : poolDBValid target db75 := ⟨readPass rootsOk 0x1c339681,db73Ok,db74Ok⟩
def db76 := MapTree.node 1253 (pe 0x100904a48c120741).1 db72 db75
theorem db76Ok : poolDBValid target db76 := ⟨readPass rootsOk 0x100904a48c120741,db72Ok,db75Ok⟩
def db77 := MapTree.node 1187 (pe 0x100a4738ec7).1 db69 db76
theorem db77Ok : poolDBValid target db77 := ⟨readPass rootsOk 0x100a4738ec7,db69Ok,db76Ok⟩
def db78 := pd 1320 75 32 0x1cb28e1058800000000512824e131c0000000072ca3a006200000000144a09300c70000000000040a605000000000000062482a1000000000000001c7230000000014598538ac700000000000282615140000000049650ca03140000000082c209036000000020545a07287070000000008339240d800000000000070c8320000000000101049036300061e20080a03287470000012384031252602d444014148a104a1e1c2010728291524943c2351100304e38c138384000000000811004159e0000000028220082b2400000000000600c34488020282480a0340f8400000000205302419820004018148a10481d11a788030291420903c334f10060522841207840000000000028e30d280000000000051c61a3da488030291420903c20000000000014728e8f
theorem db78Ok : poolDBValid target db78 := packed_db_ok rootsOk 1320 75 32 _
def db79 := pd 1353 42 32 0x104c2a0c001813028020a91ce3b1c82a09400c7000000e295c4188330ac338a834c3b0482a09416c738a82440b18e1a0d302c010271c20b0ce09c3396c0000834c0a00001891028400070ce5a00001890828439630c20b100018130e81000625002114484138ec7000000c39140000028a5f000724e021482a09416c6000000e29600000028a4e20a8250031800000000215128248031d04841286c340a604e1b0144a09400c7
theorem db79Ok : poolDBValid target db79 := packed_db_ok rootsOk 1353 42 32 _
def db80 := MapTree.node 1352 (pe 0x144a09280c7).1 db78 db79
theorem db80Ok : poolDBValid target db80 := ⟨readPass rootsOk 0x144a09280c7,db78Ok,db79Ok⟩
def db81 := pd 1386 53 32 0x41220c819c58200030a604e3b04e39c339a71e0082440a071830408092ca288183a9108072481c1400000186105220000008310291000000418814600000081440a5c00000000204a2000002051028e0000010698b428000000004094c0024b39a40582000c29cd38ec100071d038c16300000020c40a240018541262d82001259cd202c0000614e69c76000050e30ce131d6490520670a0e0008094338ec1000000000812300000082440a10000000001049e000000c338e84000000001cb20800000834c3a00000004128010c0000018330e81
theorem db81Ok : poolDBValid target db81 := packed_db_ok rootsOk 1386 53 32 _
def db82 := pd 1419 64 32 0xc298138ec0000000e384138ac40000000024530087000000000000824700000000000280470000000018138e8100000000000200470000000018138e8000000000000300470000000004138a860000000004138a8400000082901382c4000000000c3082860000012798130ec00000008284138ec4000000000c338e8700000000209102870000000010310284000000000c3182840000000020d30e850000000020d3168000000020209206c700051c2020920706100804c2a0128f4108081520989203400000000010010289100804c2a0128f400000000014808283000000001001028c00000124903286c4000000e390338ac4000000e094338ec1
theorem db82Ok : poolDBValid target db82 := packed_db_ok rootsOk 1419 64 32 _
def db83 := MapTree.node 1418 (pe 0x39645).1 db81 db82
theorem db83Ok : poolDBValid target db83 := ⟨readPass rootsOk 0x39645,db81Ok,db82Ok⟩
def db84 := MapTree.node 1385 (pe 0x18338e86).1 db80 db83
theorem db84Ok : poolDBValid target db84 := ⟨readPass rootsOk 0x18338e86,db80Ok,db83Ok⟩
def db85 := pd 1452 42 32 0x81ca1a180020728684492104a1b1841a07286c6492104a1b1041a07286c449660480b04e1a09202c149660480b00e1a09202c0102614e2b18e094338ec0102614e2b100020920280000914e121d249c1286c6492704a1b10000002884549630480b0481a09202c149630480b0081a09202c0402614e2b188094338ec0402614e2b100018538a8400050ce3a0000000000070000010011c0024508287000914a021c0024520087
theorem db85Ok : poolDBValid target db85 := packed_db_ok rootsOk 1452 42 32 _
def db86 := pd 1485 75 32 0x31231112000200c520280ca1d10000000000000000012800000000e6841204cf0000000000008240928000000000001048123c00000000000a08c444800100304e38c138344000000000000003109200000000000604622540000000000000106218000000002010720ac0000200c0a5138240e8e000000000000006194800000000000000c32600000000000000188540000000000028231118000000000000000009000000000000000c427800100605289c120744000000000000000004600000000000604622500008048252460903a00000000000018b20a8c0000000000028e52518000000000006246223da4880302944e0903c200000000000000000220000000000000051c9800000000000000000480000000000100906418000000000000000011
theorem db86Ok : poolDBValid target db86 := packed_db_ok rootsOk 1485 75 32 _
def db87 := MapTree.node 1484 (pe 0x201c920ac2).1 db85 db86
theorem db87Ok : poolDBValid target db87 := ⟨readPass rootsOk 0x201c920ac2,db85Ok,db86Ok⟩
def db88 := pd 1518 64 32 0xa44a194530b00000000a0a07202c5000b35209c728707000000e0947186ce00000081903286d9000b2d2194530f07000000c4981186d100092ce3a0b38f03000000a09c7206c5000000a09c7206c10000000000010659000000a194530ac0000001209c9206c4000000a09c7206c00000000010130a810000000020130a840000000010138a800000000010138a810000000000030a440000000000038a40000000000000000600000000000000040000000000020c4000000020245382c70000002018b28ec50000000018120c850000000000028e49100304e38c13834600000000000186550000000018b20a8f00000000000186490000000000018855
theorem db88Ok : poolDBValid target db88 := packed_db_ok rootsOk 1518 64 32 _
def db89 := pd 1551 64 32 0xc290138ac1000000e3a0130ac600071ca19cd38b00000825209c718304000001209c9102c40000012790130ac000000082a0130ec40000000020130a860000000014128a9300000020a0930ac3000000a184130ac1000000a48c1302c0000000209c738ec3000001209c9102c60000012790130ac10000000018120a8e000000000c12869900092c20a092870300091ca48c13870000092c2098538f030000000010130a8500000000000106670000000020130e8600000144a0130ec70000000000028a510000000018120a9300000081903286e7000b352198530b0761ea0c209c72874700000105a0d38ac3000000000000002600060c209c720700
theorem db89Ok : poolDBValid target db89 := packed_db_ok rootsOk 1551 64 32 _
def db90 := MapTree.node 1550 (pe 0xa050594510304).1 db88 db89
theorem db90Ok : poolDBValid target db90 := ⟨readPass rootsOk 0xa050594510304,db88Ok,db89Ok⟩
def db91 := MapTree.node 1517 (pe 0x345100304e38c138384).1 db87 db90
theorem db91Ok : poolDBValid target db91 := ⟨readPass rootsOk 0x345100304e38c138384,db87Ok,db90Ok⟩
def db92 := MapTree.node 1451 (pe 0xe384138ac6).1 db84 db91
theorem db92Ok : poolDBValid target db92 := ⟨readPass rootsOk 0xe384138ac6,db84Ok,db91Ok⟩
def db93 := MapTree.node 1319 (pe 0x100904e598120740).1 db77 db92
theorem db93Ok : poolDBValid target db93 := ⟨readPass rootsOk 0x100904e598120740,db77Ok,db92Ok⟩
def db94 := pd 1584 53 32 0x59682ca294083acb416514e141c0000028a61500000001c920684000001039874180051671ca1b1c0000038e40d000000024730e87000000001852080000083ce1a0d4284130a6160ca142098530b0430a104a19c58098508250ce2c000000000000052001209c7286c6000904e39436200028281c80b040014140e40580000e3a0130ac4000614809c560000000404e2a14000004026150e001209c9102c700093c809856280000030ce1a0c00000000000508252190330b04000414819c3619c7286734e2c04e394140e62e02825209c718306
theorem db94Ok : poolDBValid target db94 := packed_db_ok rootsOk 1584 53 32 _
def db95 := pd 1617 53 32 0x61cc098560000386514c2b000020b40e20586001058c338ac359a824c2a0083acd412104a1c1d66a0930a4020e00104981206c059a824c29c28380000081c80a140020128e30d9c0000010328699000824a294460acb416514a241c0020328e30d9c834c4a4530504000000c28c14c800412514a13052598341250e0692cc098538f03000000e39034280000051c61a7c0020928a7018a51d059454170659682ca298083acb4165148041c0000028e30d1c51d0594540106496204c29c78180000071c81a040020540a4118092ce3a0918303
theorem db95Ok : poolDBValid target db95 := packed_db_ok rootsOk 1617 53 32 _
def db96 := MapTree.node 1616 (pe 0xb2d0594540107).1 db94 db95
theorem db96Ok : poolDBValid target db96 := ⟨readPass rootsOk 0xb2d0594540107,db94Ok,db95Ok⟩
def db97 := pd 1650 53 32 0x72d229826300049250ca03140020908240d80b350498520d07102a2ce39438380010671c81b00001c340e61d86000e09c938ac359a104e39438380008271c81b0166a0930a6020eb35049852810700082ca2a006200038a71c81b00001c539240d88000409c938ac3000815059476418751671ca1c1cc3a0930a8020e81d279c72070030e824c2a0983a0741651440c1060a0b1067160600105945102c400093ca29856000020a72481b10000c540e61d86001279c7206c059a71c2098583acd106614c2c1c0000038641102b34409c728707
theorem db97Ok : poolDBValid target db97 := packed_db_ok rootsOk 1650 53 32 _
def db98 := pd 1683 53 32 0xe194540000000624c0a100028908261d8e00104a09182c3000a24e49446380000070482a380000000050cb2000001c728881000a24e490663800000000c291400000000414be000001c738085000414e4a0b63000512724c031d2588341250e060000000020a4e000414e4a00630005127248031c002893928018e001449c9280c7000a24e49826380040a814a2b00001cb28e605880000000030e46102a2cc29858380049250ca23140000020650d4e105459c728707000204e390360000106514c2b000004140e61d86000209c938ac3
theorem db98Ok : poolDBValid target db98 := packed_db_ok rootsOk 1683 53 32 _
def db99 := MapTree.node 1682 (pe 0x14598530ac7).1 db97 db98
theorem db99Ok : poolDBValid target db99 := ⟨readPass rootsOk 0x14598530ac7,db97Ok,db98Ok⟩
def db100 := MapTree.node 1649 (pe 0xe09c7206c0).1 db96 db99
theorem db100Ok : poolDBValid target db100 := ⟨readPass rootsOk 0xe09c7206c0,db96Ok,db99Ok⟩
def db101 := pd 1716 53 32 0x6150398b60000282834c2b14002433922058e00147a0128ec2000914e48816300020a80460b100024f38251d800000020110286000000809cb4080048672440b100024118661d88000001c728885000000209854080008291cc3b1c0008341261586000001c940086000000c19854080000060cc3a180008138e71d8600082a4730ec7000414e4a00638c518a824c2c0c001c541a61582000829c9416c7000714e4881630c141220ce3c0c000003922050c000000c330e86000000c49854280048672440b18001cb402205880000020d30a81
theorem db101Ok : poolDBValid target db101 := packed_db_ok rootsOk 1716 53 32 _
def db102 := pd 1749 42 32 0x30a604e2b00e384130ac4000000c111c0000030247000604e2a000020508283000104c2a180004130a84000000c291c0018138a8500030d00218000c330e8720a40d00310001c910287000834c2a142094338ac141240ca1b10e390330ac4000624e4a40e094338ac130a604e2b04e5a0b312d000061440a4d249cd202c130a734e2b04e39c7182c630a81cc5b040020720281000614c2a19249cd202c030a734e2b00e39c7182c4
theorem db102Ok : poolDBValid target db102 := packed_db_ok rootsOk 1749 42 32 _
def db103 := MapTree.node 1748 (pe 0x14338a81).1 db101 db102
theorem db103Ok : poolDBValid target db103 := ⟨readPass rootsOk 0x14338a81,db101Ok,db102Ok⟩
def db104 := pd 1782 42 32 0xa0934001c720281000614c3a18001c720280000614c3a11439c730ec7000824e2a0c0020738e8300050cc2a040014330a80000000000202098530ac608250ce2b002098530ac400071ca1a18001c728684412104a1b18419c7286c6412104a1b10419c7286c449260480b04e1a07202c149260480b00e1a07202c0102614c2b18e094338ac0102614c2b100020720280000614c2a100014338a80000000a29140000020845
theorem db104Ok : poolDBValid target db104 := packed_db_ok rootsOk 1782 42 32 _
def db105 := pd 1815 42 32 0x38e30cc3b10001433968130a834c5b00001851828400050cc5a01438c330ec7000000a19180000020241000724c2a10001c738a8500071cc3a1c001c92888700071c8321c0000039248000000e49340000028847000914c2a1d049c9286c438e724c2b10c2a0730ac138e71cc3b1882a09386c348e82440b0d238c338ec349271c80b00c29c738ac038e71cc3b10c2a0730ac050e724c2b1cc2a0d30ac130a834c2b0124a09082c3
theorem db105Ok : poolDBValid target db105 := packed_db_ok rootsOk 1815 42 32 _
def db106 := MapTree.node 1814 (pe 0x62a0938ac3).1 db104 db105
theorem db106Ok : poolDBValid target db106 := ⟨readPass rootsOk 0x62a0938ac3,db104Ok,db105Ok⟩
def db107 := MapTree.node 1781 (pe 0xe384130ac6).1 db103 db106
theorem db107Ok : poolDBValid target db107 := ⟨readPass rootsOk 0xe384130ac6,db103Ok,db106Ok⟩
def db108 := MapTree.node 1715 (pe 0x18130a81).1 db100 db107
theorem db108Ok : poolDBValid target db108 := ⟨readPass rootsOk 0x18130a81,db100Ok,db107Ok⟩
def db109 := pd 1848 53 32 0x1059894680000091440a1c002871863058e0008094338ac1000000e19c94680000091c8321c001cb38280d8cb34e39c12890759a824e094383a0d31270501c116598738241a0e92ce3a0939303000824609036000041681ce5b0c0028138e61d8e000001c710285000000e590547000512604c3b1c0000018661502b05059c72870759a824c29828380049250c41b140020940e4058a905459c728707000414e39036000041251440b140020d28e30d9cb2cc398130f0759682ca29828380048681cc3b0c002413927158600100a4730ec7
theorem db109Ok : poolDBValid target db109 := packed_db_ok rootsOk 1848 53 32 _
def db110 := pd 1881 53 32 0xa2944408000000006096506a0128e80e0800100a49286c7000000619034000040262501b180000049250d0e0000018940686000000001032000000030480a040000038250d0c000000c120280000a2cc294463800516704a1b1c0028928a4198e00144945384c70000006090340000516614e131c0000038250d080000000028644000000001012000000070501a1c0000000080c8e001049c1286c6000824e09436200049230480b040010340e40582001248c1202c000040d0390160000402614c2b1800101286715800010098530ac4
theorem db110Ok : poolDBValid target db110 := packed_db_ok rootsOk 1881 53 32 _
def db111 := MapTree.node 1880 (pe 0xc320c87).1 db109 db110
theorem db111Ok : poolDBValid target db111 := ⟨readPass rootsOk 0xc320c87,db109Ok,db110Ok⟩
def db112 := pd 1914 53 32 0xa29c04280020a51505b1906a870824160883441a4520b04000a24a290063800000000619380010528a8018c00144945300c741a204a3a0382000000000819040000018630d1c000001cd20685000000e6903408005125150031c0028928a5018eb2cc384120d0749671c8190181a0d31220d01c10001cb28e80d880000000020644000a04e494363800406914a3b180028b30a6098e0000014328885000000a1883428005166148331c0000038e4050a0000014510285000a24a29446380000072c61a3906a873824160883501a4520b04
theorem db112Ok : poolDBValid target db112 := packed_db_ok rootsOk 1914 53 32 _
def db113 := pd 1947 53 32 0x514a28816200020a51460b10000c518661d86001279cd206c0000001069014280000051460a100000020640d08000000c330e83000a2c6194363acd48661440c1ca3a4328a30608b35208c328707000504e69036000048651460b100000039a40d0000145985400c759a414209438380041e60481b000020b1865058600145841286c7000a2cc29006380000060481a00001cb10680d8c0000000020245000625229476200039691482b100000038230d1c83420a4520b04000000a294240a0d08251d01c100020928250d860000000020645
theorem db113Ok : poolDBValid target db113 := packed_db_ok rootsOk 1947 53 32 _
def db114 := MapTree.node 1946 (pe 0x1865f).1 db112 db113
theorem db114Ok : poolDBValid target db114 := ⟨readPass rootsOk 0x1865f,db112Ok,db113Ok⟩
def db115 := MapTree.node 1913 (pe 0x144945304c7).1 db111 db114
theorem db115Ok : poolDBValid target db115 := ⟨readPass rootsOk 0x144945304c7,db111Ok,db114Ok⟩
def db116 := pd 1980 53 32 0x12294743000082914a3b18000002865010a00020a49286c7000000209034000008262501b180000030261d0600041a4528ec6000a2cc294063800000515002100000030640d000000018320684000a2cc29806380010262501b180000008261d0600082a4528ec600072d228816300028a924a1b1c0014530a8018e31482a4528f06000715069036000028a61504b1c001c528a20588304e58c340706000204e48416180000051440a100000018640d080000008330e8300072c61a036300000083481a000028b30a2058e000000c318697
theorem db116Ok : poolDBValid target db116 := packed_db_ok rootsOk 1980 53 32 _
def db117 := pd 2013 53 32 0x414209436200010630ca1b10001c341a40582000e1a0d202c0000204c28816300038250ce5b000008130a205880000020d20280000614809cb6000038e80440b100000030a205080000014339680000000819434200000060480a04001c128672d820000010510298000414819436200000083480a040000030a2050c001279cd202c000071c818816200038e80440b180018520272d828252190310304412904618c18200030a834c5b04001c71863058c000e38c3182c4000a1c818816380000073480a040000030a3050c0000014331681
theorem db117Ok : poolDBValid target db117 := packed_db_ok rootsOk 2013 53 32 _
def db118 := MapTree.node 2012 (pe 0x1cd20280).1 db116 db117
theorem db118Ok : poolDBValid target db118 := ⟨readPass rootsOk 0x1cd20280,db116Ok,db117Ok⟩
def db119 := pd 2046 42 32 0x80460a1944a01182c700051ca3a10000000001f000000e0114000c34168600000000038002472008700091cc021ce584120ac4000000409380000031645000000c59040024130a87000000409140024728887000000c49380024730487000000a2104000000001939670482b10000001024100070502a1c001c128e840000010291c000412868600060480a00000412868400030ca1a18000c32868400020d01a1c82841286c6
theorem db119Ok : poolDBValid target db119 := packed_db_ok rootsOk 2046 42 32 _
def db120 := pd 2079 42 32 0x40c40a1c000c3182870000004091c0020110287000404e5a14001013968000080440a100000010244000000e59000000040046000000a09040000028246000104a3a10000c328e8400030d02a1c000c34008720a104a3b10418c328ec400030d05a1c001831028600060ce5a0440989102c400040c40a18000c318286000624c5a1521903102c640a404e5b000020d3168100000060918002471828700020c40a4c82a01182c6
theorem db120Ok : poolDBValid target db120 := packed_db_ok rootsOk 2079 42 32 _
def db121 := MapTree.node 2078 (pe 0x10131681).1 db119 db120
theorem db121Ok : poolDBValid target db121 := ⟨readPass rootsOk 0x10131681,db119Ok,db120Ok⟩
def db122 := MapTree.node 2045 (pe 0x418c3286c6).1 db118 db121
theorem db122Ok : poolDBValid target db122 := ⟨readPass rootsOk 0x418c3286c6,db118Ok,db121Ok⟩
def db123 := MapTree.node 1979 (pe 0x82903206c4).1 db115 db122
theorem db123Ok : poolDBValid target db123 := ⟨readPass rootsOk 0x82903206c4,db115Ok,db122Ok⟩
def db124 := MapTree.node 1847 (pe 0x1c928684).1 db108 db123
theorem db124Ok : poolDBValid target db124 := ⟨readPass rootsOk 0x1c928684,db108Ok,db123Ok⟩
def db125 := MapTree.node 1583 (pe 0x71ca0a0731700).1 db93 db124
theorem db125Ok : poolDBValid target db125 := ⟨readPass rootsOk 0x71ca0a0731700,db93Ok,db124Ok⟩
def db126 := MapTree.node 1055 (pe 0x10338286).1 db62 db125
theorem db126Ok : poolDBValid target db126 := ⟨readPass rootsOk 0x10338286,db62Ok,db125Ok⟩
def pairsData : List (Row × Row) := [(1,0),(1,2),(1,3),(1,4),(1,11),(1,13),(1,14),(1,16),(1,17),(1,19),(1,21),(1,22),(1,23),(5,0),(5,2),(5,3),(5,4),(5,7),(5,8),(5,9),(6,7),(6,8),(6,9),(6,11),(6,13),(6,14),(6,16),(6,17),(6,19),(6,21),(6,22),(6,23),(10,0),(10,3),(10,4),(10,11),(10,13),(10,14),(12,2),(12,4),(12,7),(12,8),(12,9),(12,11),(12,13),(12,14),(12,16),(12,17),(12,21),(12,22),(12,23),(15,0),(15,2),(15,4),(15,16),(15,17),(15,19),(18,2),(18,3),(18,4),(18,7),(18,8),(18,9),(18,11),(18,13),(18,16),(18,17),(18,19),(18,21),(18,22),(18,23),(20,0),(20,2),(20,3),(20,21),(20,22),(20,23),(24,0),(24,2),(24,3),(24,4),(24,7),(24,8),(24,9),(24,11),(24,13),(24,14),(24,16),(24,19),(24,21),(24,22),(24,23)]
def ps := decodePairs pairsData
def action0 : Action target raw := ⟨[0,1,2,4,3,5,6,7,9,8,10,11,12,14,13,20,21,22,24,23,15,16,17,19,18],[⟨262144,false,6⟩,⟨229376,false,5⟩,⟨524288,false,4⟩,⟨8456,false,1⟩,⟨7399,true,0⟩,⟨16912,true,1⟩,⟨8388608,true,4⟩,⟨7340032,true,5⟩,⟨16777216,true,6⟩],by decide +kernel,by decide +kernel⟩
def action1 : Action target raw := ⟨[0,1,3,2,4,5,6,8,7,9,15,16,18,17,19,10,11,13,12,14,20,21,23,22,24],[⟨4096,false,6⟩,⟨19456,false,5⟩,⟨8192,false,4⟩,⟨4194436,false,1⟩,⟨19923571,true,0⟩,⟨8388872,true,1⟩,⟨131072,true,4⟩,⟨622592,true,5⟩,⟨262144,true,6⟩],by decide +kernel,by decide +kernel⟩
def action2 : Action target raw := ⟨[0,1,4,2,3,5,6,9,7,8,20,21,24,22,23,10,11,14,12,13,15,16,19,17,18],[⟨4096,false,12⟩,⟨3072,false,10⟩,⟨24576,false,9⟩,⟨132,false,2⟩,⟨99,true,0⟩,⟨792,true,1⟩,⟨4325376,true,3⟩,⟨3244032,true,5⟩,⟨25952256,true,6⟩],by decide +kernel,by decide +kernel⟩
def action3 : Action target raw := ⟨[0,1,3,4,2,5,6,8,9,7,15,16,18,19,17,20,21,23,24,22,10,11,13,14,12],[⟨405504,false,6⟩,⟨101376,false,5⟩,⟨540672,false,3⟩,⟨396,false,1⟩,⟨99,true,0⟩,⟨528,true,2⟩,⟨12582912,true,9⟩,⟨3145728,true,10⟩,⟨16777216,true,12⟩],by decide +kernel,by decide +kernel⟩
def action4 : Action target raw := ⟨[0,1,4,3,2,5,6,9,8,7,20,21,24,23,22,15,16,19,18,17,10,11,14,13,12],[⟨4096,false,12⟩,⟨11264,false,10⟩,⟨16384,false,8⟩,⟨131204,false,2⟩,⟨360811,true,0⟩,⟨524816,true,2⟩,⟨4194304,true,8⟩,⟨11534336,true,10⟩,⟨16777216,true,12⟩],by decide +kernel,by decide +kernel⟩
def acts : List (Action target raw) := [action0,action1,action2,action3,action4]
def words : Array W := #[31,992,1023,4096,4098,4224,5088,5090,5120,31744,262144,263136,263138,266240,267234,293888,294912,1015808,1019904,1047552,1082401,1082431,1086499,1113121,1344545,1344547,1375267,2065441,2069539,2164802,2194498,2195426,3115074,3116002,3144770,3275875,3275903,4164707,4164735,4329604,4329631,4330468,4330495,5214340,5412005,5412031,5412837,5412863,5674151,6520806,8659208,8659231,8659944,8659967,8682760,9741609,9741631,9742313,9742335,9745707,9764137,11512810,12988812,16778210,16808960,17039360,17040354,17318416,17318431,17318896,17318911,17333776,17793024,17809936,17810416,17825776,17825792,17859617,17859619,17863715,17890339,18121763,18400817,18400831,18401265,18401279,18415153,18662961,18662963,18677299,18842659,18859569,18859583,18863667,19921986,19922514,19922930,21648020,22008820,22189223,22451367,24117238,25977624,25985016,26518825,26518827,26522923,26541355,32505856,32537600,32539681,32573506,32574434,32603202,32607331,32607359,32641156,32642020,32668804,32674981,32675007,32768000,32776456,32777192,32800744,32801827,32810281,32810303,32865346,32865610,32912364,32937127,33115122,33521664,33523778,33527874,33528006,33528806,33530120,33537006,33547032,33553474]
def nd := structPlanChunk words ps 8 92 12
def ne := structPlanRead words ps 8 92 12
theorem prev0Ok : Consistent target raw 0 .nil := trivial
def v1 : MapTree PlanNode := .nil
theorem v1Ok : Consistent target raw 1 v1 := trivial
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def j4 := hybridNode acts v3 db126 3
theorem chk4 {tab : MapTree PlanNode} (h : tab.all j4=true) : Consistent target raw 4 tab := hybridLevel (T:=target) (raw:=raw) (k:=3) (db:=db126) (acts:=acts) (prev:=v3) (tab:=tab) v3Ok db126Ok h
theorem br4 {v l r} (h : j4 v=true) (hl : Consistent target raw 4 l) (hr : Consistent target raw 4 r) : Consistent target raw 4 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=3) (db:=db126) (acts:=acts) (prev:=v3) v3Ok db126Ok h hl hr
def v4b0 := nd 10 0xbf6a894dfe6a5543fcaa15400 10 0x137a140120f1a844e2812a9bd0a0090786422c140954de8500483c3210a0481a82662a4220de97488580553579401102f4b644280ea0b99e70907804e2b0f0154d54500440bd26910883ad41831c2315d14488240541733ce120ee29c561a02a9abca008817a412214075 76 0x9108b8880ffdd56731c90f4e668f365b365269906b6748969872ea7c08e27a6728597555468f8e23d8116e3f61b8a818c0ea571c9f5b0680028ab65fef1398548a2988a19970694ca39d80028933b7f37d36dfe7c02882c8e18c9df0ee2298
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v4b0Ok : Consistent target raw 4 v4b0 := chk4 (tab:=v4b0) (by decide +kernel)
def v4b1 := nd 10 0x2a894dfe6a5543fcaa15400 9 0xbb0a8090571694e110654df0500480b8b4268883a82c629c2416199144240553551401182f4bc90280ea0bb0a709078d4e32110654df0500480c6a6990883a82e629c241e35449c2405417314e120f0ca2120602a0bc8a70907864e0b09035 76 0xc7e9787c17c5fb1bdd7c7e9771f743061b89a9ba284edb8543f56b3c7a52e9b68e39cb48a298957e91e490bf78daf7e957e9177c722b68a298946daa8842edf7d800293d05948c988955b4a692f3948bbf5a1f1b4a6
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v4b1Ok : Consistent target raw 4 v4b1 := chk4 (tab:=v4b1) (by decide +kernel)
def v4b2d := ne 0x9be0a00905864d0c09035
def v4b2 := planBranch v4b2d v4b0 v4b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v4b2Ok : Consistent target raw 4 v4b2 := br4 (v:=v4b2d) (by decide +kernel) v4b0Ok v4b1Ok
def j5 := hybridNode acts v4b2 db126 4
theorem chk5 {tab : MapTree PlanNode} (h : tab.all j5=true) : Consistent target raw 5 tab := hybridLevel (T:=target) (raw:=raw) (k:=4) (db:=db126) (acts:=acts) (prev:=v4b2) (tab:=tab) v4b2Ok db126Ok h
theorem br5 {v l r} (h : j5 v=true) (hl : Consistent target raw 5 l) (hr : Consistent target raw 5 r) : Consistent target raw 5 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=4) (db:=db126) (acts:=acts) (prev:=v4b2) v4b2Ok db126Ok h hl hr
def v5b0 := nd 9 0x3a3748bae8ba00 6 0x13551401182f4823c28220ec9abca008c56c4d200c090364de85004a4b7a1138a0984b26f42802525bd085044240d93579401186d88040281806c9abca009054c20140c09036 76 0x881ba798e394b5698af87c682cd50160941dd78625e65e6183f12013385df69ba1c5ad971dd78491e0a6155b3941dd7134c651428eeff41dd7
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b0Ok : Consistent target raw 5 v5b0 := chk5 (tab:=v5b0) (by decide +kernel)
def v5b1 := nd 10 0x8adce45cba17400 6 0x4d5e500460bd21910d8a03b02e679c2525bd38ac3c240589c5ec8500420000000000a09410492209137a7158780a82e679c2525bd38ac342405817314e1292de9c221e0602c0b98a709496f4e110b09036 76 0x890a7ed3fc3905d08c888e1a9550e1fe930e1988e1a95339828a0640288e1a7e2c1a21570a1988679892d7d2d5a2abd886796fd451c85a2abd
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b1Ok : Consistent target raw 5 v5b1 := chk5 (tab:=v5b1) (by decide +kernel)
def v5b2d := ne 0xb98a709496f4e100903016
def v5b2 := planBranch v5b2d v5b0 v5b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b2Ok : Consistent target raw 5 v5b2 := br5 (v:=v5b2d) (by decide +kernel) v5b0Ok v5b1Ok
def v5b3 := nd 11 0x966ff1cfb425168b8e897422e2e82e800 12 0x4d54500460bd240f0a0883b138bd10a0084000010648900012006c49207a481e14075a830638482ba2893900480b26b2280c305d1448064240589c5ecc50042000008000008941209224113a28900480a82e629c2525c5449c44240593579401186d8a444281806c9abca008c36c5220140e09605cc5384a4b7a893898480b26aa2802305b1487850401d817314e1292dea222120602c0b99e709496f4e2b270f016 76 0x8a6e9994bd132b118af8a6db0ca3e85f0522988a5f3b5b9257547b9758a1af1086284e4a406a8a18d53a4723503640289dcd1ee29a39e5f61989974dd8b8a807a6dc089968c3f64648d785c0898ad85e94741390e1989858034da6834a6dc089445bba4f4afbe2abd89280f7484b68e4b975
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b3Ok : Consistent target raw 5 v5b3 := chk5 (tab:=v5b3) (by decide +kernel)
def v5b4d := ne 0x9abca030c17a43221c16016
def v5b4 := planBranch v5b4d v5b2 v5b3
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b4Ok : Consistent target raw 5 v5b4 := br5 (v:=v5b4d) (by decide +kernel) v5b2Ok v5b3Ok
def v5b5 := nd 10 0xbde9a68cba17400 6 0x9c5e8450042000008324480009003624903d268f0883a82e629c2525bd38c84c441989d49c450042000000000001000100c00830000000024f224913d24910b00a938840000000000000008000806004180000004803f12481e92488501d53561406182f4923c382c02c9aa8a008c17a491e1b14076 76 0x8aa490a4aec0c0522988a9bbfbae2459493d958a8d7552e7fa631fbae8a8d721cf49b16f5ec88a8356661b843d418168a834784c75465808c8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b5Ok : Consistent target raw 5 v5b5 := chk5 (tab:=v5b5) (by decide +kernel)
def v5b6 := nd 10 0xaa64c7bd9232400 6 0x153152118ae8ac40321202c0b99e709496f4e362b0d016054c548462ba29110c8480b26f82802505c534c850441d89c49cde847480410000000c9020400012d88244e29c64220ca4e24e6f423a40208000000648902012006c4120714d3211075 76 0x8b19bb69c9f202c42028b1970f810ed382fcf18b0dd93c2103edc5e028aede9b658413114c988aecd07ff8e7e4a2f7e8aecd0132f4b2252298
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b6Ok : Consistent target raw 5 v5b6 := chk5 (tab:=v5b6) (by decide +kernel)
def v5b7d := ne 0x9aa8a008c17a4d1e1411076
def v5b7 := planBranch v5b7d v5b5 v5b6
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b7Ok : Consistent target raw 5 v5b7 := br5 (v:=v5b7d) (by decide +kernel) v5b5Ok v5b6Ok
def v5b8 := nd 10 0xfffa2d16e8a2e2e7457445cba17400 12 0x4de85004a4c31f8a050481b26aa2802205b16cdc78441d93551401182f4b63c28220ec069a8808837a493b1e160164d54500440bd249b8f0a03b26aa2802205e934c878441d93551401102d8a46e44220ec9aa8a008816c52371e100764d54500440bd24190f0a03b26aa2802305e9488850441d93551401182f2a43c28220ec0998a908c57459201909016 76 0x8fa860ff63ac4b41dd78e457f0bfef3613b3c08e12f19187f508400988d9e86ead82d848d2f68d9d808982b04d04ec88cd7be2327f84b32b878cb8f6aa7a1f21733c08ca64448a45ef02b3c08ca0de48b7bd7b32b878c8669300320c8780988c5cf81b785f9676dc08c045d16c1cdbb6412a
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b8Ok : Consistent target raw 5 v5b8 := chk5 (tab:=v5b8) (by decide +kernel)
def v5b9d := ne 0x998a908c57458221909016
def v5b9 := planBranch v5b9d v5b7 v5b8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b9Ok : Consistent target raw 5 v5b9 := br5 (v:=v5b9d) (by decide +kernel) v5b7Ok v5b8Ok
def v5b10d := ne 0x9aa8a008c16c571e1811076
def v5b10 := planBranch v5b10d v5b4 v5b9
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b10Ok : Consistent target raw 5 v5b10 := br5 (v:=v5b10d) (by decide +kernel) v5b4Ok v5b9Ok
def v5b11 := nd 10 0x8b5d05cd1617400 6 0x135514011030a9a643c220ec0b98a70949864e32110906605cc5384a4c32719088400b26f8280c50619449c64240589c61a45c0208000000000022504224880450ca24e1202a0b98a70949864e0a0903016 76 0x952aa2b3e88d23118af9527a6c8361dee63d959527a6c6618e9c955959418db382f10a2a406a9416bf6a13af0e3640292f39480127a6f72abd
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b11Ok : Consistent target raw 5 v5b11 := chk5 (tab:=v5b11) (by decide +kernel)
def v5b12 := nd 9 0x3a3748bae8ba00 6 0x13551401102f4b6923c280ec0a98a708837a494322160164d54500440bd24a1910a03b26aa2802205e9250478501d817314e12931a9c64220602c0b98a70949874e321209016 76 0xa135fe868ce3caabcc89c26d3173b836c62df59c26cfe14824203910f9b3eb48de88377d54df957e91e48fd1fa725959533a462f4d4ab96d95
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b12Ok : Consistent target raw 5 v5b12 := chk5 (tab:=v5b12) (by decide +kernel)
def v5b13d := ne 0xb98a70949864e361103016
def v5b13 := planBranch v5b13d v5b11 v5b12
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b13Ok : Consistent target raw 5 v5b13 := br5 (v:=v5b13d) (by decide +kernel) v5b11Ok v5b12Ok
def v5b14 := nd 10 0xfffa2d16e8a2e2e7457445cba17400 12 0x5cc5404a3b8b4a7088180b02e62a0251dbda93c4424058173150128eded29c241202c0b98a809476f694e110906605cc5404a3b7b4a7088400b02e178a850dbd9d18ac5035817c3c94282f4ca92543c28c0b61e4a1417a62492f1e14605b0f250a1bd2fa4969180b0078792850de97d24a48c55817c3c94282f4c092543c28c0819e908837a5d491e16016 76 0xc7e9787c16d87cb33eec7a24e07157c4ec9beec7976b3f1d0eb1e4beec797686b5c3130a4beec797686987a1ded63eec2a1f5c013d8fd0b67aba492bb7367dfbdf80caf24115730a03a66faaa5e3fd6db9cb38813b6a5a2086080e00f3fc92a58d2326f56677d54d0a139cce7a43bbe478d6
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b14Ok : Consistent target raw 5 v5b14 := chk5 (tab:=v5b14) (by decide +kernel)
def v5b15d := ne 0xa99e908837a5b491e16016
def v5b15 := planBranch v5b15d v5b13 v5b14
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b15Ok : Consistent target raw 5 v5b15 := br5 (v:=v5b15d) (by decide +kernel) v5b13Ok v5b14Ok
def v5b16 := nd 9 0x3a3748bae8ba00 6 0x13751401202f4e29228220ec9bd0a009017e714314110764dd45004a0b8b6218c0883b26ea2802505c5b10c50401d816314e1292e2d2c6221202c0b18a709496f6b631109016 76 0xffdf061fbfc3447d4dffeb315400fff6afbbf0fb6739b591679e0c207fb655473cbef50fc207d9a0834671a7df800bed977b5a29b58cd804be
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b16Ok : Consistent target raw 5 v5b16 := chk5 (tab:=v5b16) (by decide +kernel)
def v5b17 := nd 9 0x3a3748bae8ba00 6 0x16c3dc5283050292543c28c9aa8a008817e7a521e11076055941a820c13f24950f0a302d87b8a40605ed24a878518156506a082fcf692543c28c9ba8a009017a71521411076 77 0x2090dc5c0933d5d0aca9041f8ff09fa1efc469881f5d1973acf702f551c0c2dc8ae36f711356e204e064f3737bec4d40f01d714684fbbbb40098
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b17Ok : Consistent target raw 5 v5b17 := chk5 (tab:=v5b17) (by decide +kernel)
def v5b18d := ne 0x9ba8a009418079431411076
def v5b18 := planBranch v5b18d v5b16 v5b17
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b18Ok : Consistent target raw 5 v5b18 := br5 (v:=v5b18d) (by decide +kernel) v5b16Ok v5b17Ok
def v5b19 := nd 10 0xfffa2d16e8a2e2e7457445cba17400 12 0x4cc5484a2c33a2c0c8480b02a629c220e31e9247858059355140110318f4923c280ec0b98a709458683431909016054c538441c53d248f0b00b26aa280220629e92478501d937514012831af48628220ec0b98a709458d7443190901605cc5384a2c33a238c8480b26ef280250e35b10c50300d937794012870cd88e281806c9bbca00943866c43140e096 77 0x85c1cfcaa7fb0df509542998b9ef6182915e73614cc568bca02b05b9cf0a52b7083b2036ae60e851a5735101edff824ec28d2acd0b379cf19ede11cc5f124f4fc99a9bf076d9f95458b0a1b24983915a020f033e8c524c17dc50c774bc8ff081e0b5851416b552df340f05a02946a753a9cda07
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b19Ok : Consistent target raw 5 v5b19 := chk5 (tab:=v5b19) (by decide +kernel)
def v5b20d := ne 0x15060c708c58374582009016
def v5b20 := planBranch v5b20d v5b18 v5b19
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b20Ok : Consistent target raw 5 v5b20 := br5 (v:=v5b20d) (by decide +kernel) v5b18Ok v5b19Ok
def v5b21d := ne 0xb18a709496f69631108016
def v5b21 := planBranch v5b21d v5b15 v5b20
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b21Ok : Consistent target raw 5 v5b21 := br5 (v:=v5b21d) (by decide +kernel) v5b15Ok v5b20Ok
def v5b22d := ne 0x10a24e22801040000008001112920024402086422714095
def v5b22 := planBranch v5b22d v5b10 v5b21
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b22Ok : Consistent target raw 5 v5b22 := br5 (v:=v5b22d) (by decide +kernel) v5b10Ok v5b21Ok
def j6 := hybridNode acts v5b22 db126 5
theorem chk6 {tab : MapTree PlanNode} (h : tab.all j6=true) : Consistent target raw 6 tab := hybridLevel (T:=target) (raw:=raw) (k:=5) (db:=db126) (acts:=acts) (prev:=v5b22) (tab:=tab) v5b22Ok db126Ok h
theorem br6 {v l r} (h : j6 v=true) (hl : Consistent target raw 6 l) (hr : Consistent target raw 6 r) : Consistent target raw 6 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=5) (db:=db126) (acts:=acts) (prev:=v5b22) v5b22Ok db126Ok h hl hr
def v6b0 := nd 11 0x1281cf2b94a853032800 7 0x4e2f464eaf404e4444050861209000010181200b448206c4720140c0362712758538522742c88965a20213124824400009004802d12081b10c8850300d89c61621589d09f0c80810d2412000020942401689040d88640281c12c9aa8a009016c431e18141107727427185b2728582c6c905020009cc69209000000401200b449206c431e181107627427180e765274008091092413248020802401689040d8863c28200ec9bd0a0098b6f3f14110a09037 76 0x861fe555b2d00ff9a078614a794f8bc9cfc2078613e5fba47922cda078605d8d608eb25cec078604bf32dff5170c2078602d9f11a7cc9fc207851c6370e96eb1c93ee
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b0Ok : Consistent target raw 6 v6b0 := chk6 (tab:=v6b0) (by decide +kernel)
def v6b1 := nd 10 0xa7e3a4bcca19400 6 0x44d438462ba2198100c8480ba6b2280c405d11c8064502405c9c89c5eac9cde9dea8d622ca4403c620a00800000080020d224113a23900c8480b26b2280c405d10c8068642405d3591406202e8864432281202e9ac8a03101744320191709017 76 0x8828e6e48dbdc4f3b8187978a5c442204db449879670b91b2bf618a49878cb2d3c2f089712b1878c4c9b8a0e91ddc49878ba37980195edc049
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b1Ok : Consistent target raw 6 v6b1 := chk6 (tab:=v6b1) (by decide +kernel)
def v6b2d := ne 0x4e84e2f4e4e6f5058d1448060c41401000001100045b448227443221909016
def v6b2 := planBranch v6b2d v6b0 v6b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b2Ok : Consistent target raw 6 v6b2 := br6 (v:=v6b2d) (by decide +kernel) v6b0Ok v6b1Ok
def v6b3 := nd 10 0xc42ab7196119400 6 0x9aa8a008c16c43371e1b110774d54500460b6219b8f0a0803b93a3b2938bcd936650102106004180201004803f12481e90c8850441d93551401202f4863c3628220ee4e84e24e4ecb0b858da28800d9882013480120802401689240f2863c28220ec0b98a7098b6f4e27110f09017 76 0x892c25ce8ced05532078924b7a80d6994432078903c2ec43355dcd4df88f9985415eeac57edf88da51d7b8742bcc20788adfeb5f696ada8430
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b3Ok : Consistent target raw 6 v6b3 := chk6 (tab:=v6b3) (by decide +kernel)
def v6b4 := nd 11 0x2092f23bc5e48a000 6 0x1b3138bb297312a7690142106004100200004803f12481e9247850441d89d49c9da89c5da4d98b98fe26c681000002f3004004192040000127912489e92478580549c9d989c5d94d98b98db26c681000002f3004004192040004803f12481e92478501d53551401182d890643c28220ee9abca009056c5220140c0903727386a868272271867358cb4d124009cc000000000051282892440226f51271109016 76 0x8a7c8b9d0e50bd7d4df8a7ba6088322cee7bae8a7ba2d28fc382bdec889b39079e3525368ec689968c0e3f9e7d2fbd7898ac1db997174bda19
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b4Ok : Consistent target raw 6 v6b4 := chk6 (tab:=v6b4) (by decide +kernel)
def v6b5d := ne 0x9aa8a008c16c4337221411077
def v6b5 := planBranch v6b5d v6b3 v6b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b5Ok : Consistent target raw 6 v6b5 := br6 (v:=v6b5d) (by decide +kernel) v6b3Ok v6b4Ok
def v6b6d := ne 0xb98a7098b6f4e110a0903017
def v6b6 := planBranch v6b6d v6b2 v6b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b6Ok : Consistent target raw 6 v6b6 := br6 (v:=v6b6d) (by decide +kernel) v6b2Ok v6b5Ok
def v6b7 := nd 11 0x11f60c31956873473800 7 0x13551401182d8926e3c28220ee9be0a031816f4e361411030172712752737b17b02c0c341100f1800001089020280412c88244de9c6c220602c0b98a7098b6f4e3213110301727181027386627b320091000000088023200612d88244de9c64241202c4e70204e2f424b932022400000432408130104b6209137a7190884833138939c08c0813e0040488000008448113203096c41226f4e321108016 76 0x8ab032baae45253b2078aa075a93b6f42647958a9f5c06127933a1d958a9bbfbae158162b3ac8a9ac342fe309b6bd958a9ac06f3d531a2bd958a9ac06d68c3c85d595
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b7Ok : Consistent target raw 6 v6b7 := chk6 (tab:=v6b7) (by decide +kernel)
def v6b8 := nd 10 0xd4e557c18b19400 6 0x78d53d2711c8010420a00800000a941209824113a29100c8480b13a939c36c361389789a45100e98000000c9021400016d88244e29c64220602d51154031057a4929241e151479de8f048c5bd2494918f0a8a39391389731b313caa8089002000000000000040000a1c91a0000092019244f49252463c2ac02628379417a49291f1e15147 76 0x8b0d176fd35d04242028aecd07ff7fa663a5958ae1abff7f355ce90d28ae1abcc40efcc616628ae0922917f9bd9ec628acc5b3f449303b5c33
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b8Ok : Consistent target raw 6 v6b8 := chk6 (tab:=v6b8) (by decide +kernel)
def v6b9d := ne 0x9c89c4d88d84b98b18000088084c0000002000000002000010e4890001000fc49007a492a1f1e146
def v6b9 := planBranch v6b9d v6b7 v6b8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b9Ok : Consistent target raw 6 v6b9 := br6 (v:=v6b9d) (by decide +kernel) v6b7Ok v6b8Ok
def v6b10 := nd 9 0x3f39497b28ca00 6 0x9c89c4d98b989c8006100100000000000004020221c9320000092089244f4925a463c02c0b98a7098b6f4e362b110901705cc5384c5b7a71915898480b8238a0de50de924b47c785005c44c506f292f492583e3c2a02e08e29679437a492c1f1e14027 76 0x8b22873650e4e6e03868b1a5592c75381ef7088b15d07d17a529b97088b0e504c7d7e2cf73578b0e4fd09dbd24d24178b0e4fca9f185279f60
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b10Ok : Consistent target raw 6 v6b10 := chk6 (tab:=v6b10) (by decide +kernel)
def v6b11 := nd 9 0x3f39497b28ca00 6 0x9c89c548cd989c0080810000021c922000000038927cf4925e523c28c0b98a7098b6f4e322c1108017013141bca1bd2496920f0a00b8098a0de51de924b48c785405e77a3c12316f4925a463c2802f51502361057a492c241e15017 76 0x8b4ba39d1b376fec3fa8b243f8dc69e94426558b23a10cb820862a7f68b23a0df78802f26a5e8b23a0d979daf5a2d868b23a090d85f7e058b6
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b11Ok : Consistent target raw 6 v6b11 := chk6 (tab:=v6b11) (by decide +kernel)
def v6b12d := ne 0x13bd1e0918b7a492c231e15017
def v6b12 := planBranch v6b12d v6b10 v6b11
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b12Ok : Consistent target raw 6 v6b12 := br6 (v:=v6b12d) (by decide +kernel) v6b10Ok v6b11Ok
def v6b13d := ne 0x9ac8a03101745220191409017
def v6b13 := planBranch v6b13d v6b9 v6b12
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b13Ok : Consistent target raw 6 v6b13 := br6 (v:=v6b13d) (by decide +kernel) v6b9Ok v6b12Ok
def v6b14d := ne 0x3b61393b5138bb4bb59731f58d0200078c01001064810000049e049227a491e1614016
def v6b14 := planBranch v6b14d v6b6 v6b13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b14Ok : Consistent target raw 6 v6b14 := br6 (v:=v6b14d) (by decide +kernel) v6b6Ok v6b13Ok
def v6b15 := nd 10 0x33bb59944bcca19400 7 0x4d54500460b62919110a0883b8098a0de505e924c4a4785451c9c89c4d84d88b98b18000088084c0000002000000002000010e4890001000dc49047a49312a1e14604714b3ca2bd249696118f00b82e62a0262dbd38dc44240c05c153152118ae8a44e40321202e02628379417a492f291e15147 76 0x8bcb6015295ff0cf6af8bb3addbdf0d57db2ef8bb294891082a1a655c8bac0656aebfb2c54468b8970a7b61adb29abd8b537d911e9108697758b4cbd4642d2b832ad2
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b15Ok : Consistent target raw 6 v6b15 := chk6 (tab:=v6b15) (by decide +kernel)
def v6b16 := nd 10 0x955f062d2619400 6 0x1731501316e29c6e4e221202e9aa8a008c17a43371e141107705cc5404c5b7a71b95888480ba6b2280c405d1608064502405de349c450020882802000402a58482608004e8b040321202c0b98a8098b6f4e3c271109017 76 0x8c21e6db90737da66198c13d158d14a93dc4df8c046a329657ca4ca198bf875ed7611a3acb2a8bf75c4a4d1b94ea12a8bd56a37e1c66c84a19
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b16Ok : Consistent target raw 6 v6b16 := chk6 (tab:=v6b16) (by decide +kernel)
def v6b17d := ne 0x8e28879417a492f2e291e147
def v6b17 := planBranch v6b17d v6b15 v6b16
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b17Ok : Consistent target raw 6 v6b17 := br6 (v:=v6b17d) (by decide +kernel) v6b15Ok v6b16Ok
def v6b18 := nd 10 0xf8f068a5c430400 6 0x4d58501860bd24990f0b0a00bbd69b3138973139008202480409204000012fb12489e924c87858059e74d989c4b989c8041012402049020402401f89240f492643c280ec9aa8a008c16c52371e1411077272271170030810000000000000045240304902000c401f09240d8a46e3c220ececc4e228010441801164a10004200f049207a521e1411076 76 0x8cafed2a2550688ae9d8caed386fc5a59c849d8caed05108fb0d9e7b78ca841033e3d9bfddc08ca7276015478d3b3c08c7499e59e493440098
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b18Ok : Consistent target raw 6 v6b18 := chk6 (tab:=v6b18) (by decide +kernel)
def v6b19 := nd 9 0x3f39497b28ca00 6 0x109c4a25292e8a46e42401204e326251294974523426201509775f0a030c0ba291a12900a84bbaf85018605d148d484805025dc40b22a082e8a46842402a12e9aa8a008c16c5b321e1411077 76 0x8e4717b4213b3e67ef48d7e104c348ebd29c228d7e0ff9621b31e21b28d59a708ea0450bb8f48d59a5e8c27543d0b838d57e876ae3430976af
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b19Ok : Consistent target raw 6 v6b19 := chk6 (tab:=v6b19) (by decide +kernel)
def v6b20d := ne 0xb98a7098b6f4e36321103017
def v6b20 := planBranch v6b20d v6b18 v6b19
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b20Ok : Consistent target raw 6 v6b20 := br6 (v:=v6b20d) (by decide +kernel) v6b18Ok v6b19Ok
def v6b21d := ne 0x998a908c5745827201909017
def v6b21 := planBranch v6b21d v6b17 v6b20
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b21Ok : Consistent target raw 6 v6b21 := br6 (v:=v6b21d) (by decide +kernel) v6b17Ok v6b20Ok
def v6b22 := nd 9 0x3f39497b28ca00 6 0x1d7c280c302e8a47468402812e4ac8a908837452393420150974d54500440b6291b990f0883ba6aa2802305e948c87850441ddd7c280c306e8a4704c401202eebe1406183745238252009017 76 0x906173244261f74f94a906171c62addc22ca4a8eda54de8e7f181bcaf8ea7c7641780bf209878e6b837b9c5135b3a4a8e6b8328c9ddaa6bfda
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b22Ok : Consistent target raw 6 v6b22 := chk6 (tab:=v6b22) (by decide +kernel)
def v6b23 := nd 9 0x3f39497b28ca00 6 0x17314e13171a9c644e221202e0b98a7098b864e3627110901705cc5384c5c3271913898480b82e629c262e1938c844240c05dd7c280c302e8a47a6a402812e3ac8a9088374523d342015097 76 0x95c4f807ae95d277f089572a8822a07dfdf708956e236c7a5987a97089527a6c835306ffb3ac926afece0007dbe174c926afdadd878cef69db
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b23Ok : Consistent target raw 6 v6b23 := chk6 (tab:=v6b23) (by decide +kernel)
def v6b24d := ne 0xebe140618174523a342015097
def v6b24 := planBranch v6b24d v6b22 v6b23
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b24Ok : Consistent target raw 6 v6b24 := br6 (v:=v6b24d) (by decide +kernel) v6b22Ok v6b23Ok
def v6b25 := nd 9 0x3f39497b28ca00 6 0x1c0a304a083049282543a2812e9be0a031816f514e271109017054c548462ba2921900c8480ba6aa2802305e9250c7850441dc15350e118ae88e8640321202e9abca008c36c474320140c037 76 0x9d024740ca1340b7ed19cd7d6b2aff0de2b6819ca6753426e60d674499c15e96161d9c6c0726992fce7d6eb4ff5bc9097b9431a0659193cc4e
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b25Ok : Consistent target raw 6 v6b25 := chk6 (tab:=v6b25) (by decide +kernel)
def v6b26 := nd 10 0xb968086db654400 6 0x95614e1106f49492583c2a02e0b61f1a1837a4a492c1e140274d54500460bd29218f0a0883b82f8792860de92d24a8745025c03c3c94302f49492523c2a28e6866844e26826804e467e7d61688060c0080000000000002000010c40000012001c493a7a4a492a1e146 76 0x9e297d25159f0932cc59e297d1f16fa36da80e9e0df7a9f1d23d832df9df2c1be3af0e7599659de78893bc74e8164e19de66f40edea31e174e
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b26Ok : Consistent target raw 6 v6b26 := chk6 (tab:=v6b26) (by decide +kernel)
def v6b27d := ne 0x998a908c5745843201909017
def v6b27 := planBranch v6b27d v6b25 v6b26
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b27Ok : Consistent target raw 6 v6b27 := br6 (v:=v6b27d) (by decide +kernel) v6b25Ok v6b26Ok
def v6b28d := ne 0xb98a8098b864e37271109017
def v6b28 := planBranch v6b28d v6b24 v6b27
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b28Ok : Consistent target raw 6 v6b28 := br6 (v:=v6b28d) (by decide +kernel) v6b24Ok v6b27Ok
def v6b29d := ne 0x15414c90905745238212009017
def v6b29 := planBranch v6b29d v6b21 v6b28
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b29Ok : Consistent target raw 6 v6b29 := br6 (v:=v6b29d) (by decide +kernel) v6b21Ok v6b28Ok
def v6b30d := ne 0x13bd1e0918b7a492e291e15147
def v6b30 := planBranch v6b30d v6b14 v6b29
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b30Ok : Consistent target raw 6 v6b30 := br6 (v:=v6b30d) (by decide +kernel) v6b14Ok v6b29Ok
def v6b31 := nd 10 0x386c86bc70cca19400 7 0x20c791420de96d24a8785005c0963dc5186f4b692523c2804e903cce28817a5b491e14040174df0800060000000000000010000042240a89410006200937aaa29c160884ba6f8400012080000000000008000021100544808003104c9bd5514dcb04425c15314e1106f49286643c2c02e9aa8a008817a4943321e14077 76 0xa17c6fc8bfb7d01931ea17c6f7266a7a5331faa135fe868bf617506df9f7c063d6abf5b3c9de9f7c04d961c2761e7069e48314b4fe3630b6e49e482e155c8416e19fe
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b31Ok : Consistent target raw 6 v6b31 := chk6 (tab:=v6b31) (by decide +kernel)
def v6b32 := nd 9 0x3f39497b28ca00 6 0x100bc8a082f4b69254523c28e9ab0a030817a5c492d1e140172418f88441bd2e24960f0a80ba6ac280c205e96d24b4785005c9563e21106f4b692583c2a02f5b154030c57a5c49291e15147 76 0xa1c2e0b49b726c1f1faa1bf8179f3a936224f6a1bf80fe13e82dfd5b6a1bf7e28c729360c41ea1bf7dace7682de74dea17d8c6cbabe0ce0dd2
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b32Ok : Consistent target raw 6 v6b32 := chk6 (tab:=v6b32) (by decide +kernel)
def v6b33d := ne 0x15b154030c57a5b49291e15147
def v6b33 := planBranch v6b33d v6b31 v6b32
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b33Ok : Consistent target raw 6 v6b33 := br6 (v:=v6b33d) (by decide +kernel) v6b31Ok v6b32Ok
def v6b34 := nd 9 0x3f39497b28ca00 6 0x3c3c9430af4be924e462a02e01e1e4a1817a5f49291e1514705f0f250c1bd3024948f0a00382f8792860de98124a0785005c17c3c94306f4c0924e3c2804e0be1e4a1837a5f492a1e14017 76 0xa5a1fd95f059777f329a58dce7c3135c1bcf83a58d22d09c55e6c6ce3a58d185c5c0e0ec4407a58d18060bcfb52ea43a58cb52962af850b5a7
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b34Ok : Consistent target raw 6 v6b34 := chk6 (tab:=v6b34) (by decide +kernel)
def v6b35 := nd 9 0x3f39497b28ca00 6 0x15350e118ae8c28640321202e0b6024a1857a5f492c230100705f0f250c0bd2fa495148f0a382d8792860de97d24b4785005c9563e21106f4be92583c2a02e0ae1eea1837a5f49292314007 76 0xa9e9f6c4fe368f1616ca5e3fcebdb64f7db8f6a5d326153e6a2111483a5cfc3896a20eafe6a7a5cfc30d8a5fe2d9767a5a2085a823ad6bf112
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b35Ok : Consistent target raw 6 v6b35 := chk6 (tab:=v6b35) (by decide +kernel)
def v6b36d := ne 0xae1eea1837a5f49282314017
def v6b36 := planBranch v6b36d v6b34 v6b35
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b36Ok : Consistent target raw 6 v6b36 := br6 (v:=v6b36d) (by decide +kernel) v6b34Ok v6b35Ok
def v6b37d := ne 0x4b14b28c37a5f49291e14027
def v6b37 := planBranch v6b37d v6b33 v6b36
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b37Ok : Consistent target raw 6 v6b37 := br6 (v:=v6b37d) (by decide +kernel) v6b33Ok v6b36Ok
def v6b38 := nd 10 0x25e7e5944bcca19400 7 0x26aa2802305e9990c7850441dc17c3c94306f4ca92523c2800e0ab0a250417a6249322a1e147058c5384c4b7b1a719088400b82d87a6860de98924b8785001c16c3c94306f4c4925e3a2812e01e1e4a1817a6249291e15147 76 0xc4578023190a175d2feba492b60dd6d6ad101fb11420392cf2798c899af9ee00d0682c0d7acdaf2410d54800f5b11eaaf23b35c56a36fefdc1aee20c0d8245a4e0d3d
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b38Ok : Consistent target raw 6 v6b38 := chk6 (tab:=v6b38) (by decide +kernel)
def v6b39 := nd 9 0x3f39497b28ca00 6 0x1731501312e2d29c4e221202e9be0a031816f694e2c110901705cc5404c4b7b4a715888480b82e62a02625bdad389c442405c1731501312ded29c22120602f302a4378836f6746361411057 76 0xc82fde9f359c54b8d61c820e78bb810f2b6caec81261f63b80a15f161c80710fb5f4d42b9161c797686b5b43b23c205c45fa9e539671693d8d
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b39Ok : Consistent target raw 6 v6b39 := chk6 (tab:=v6b39) (by decide +kernel)
def v6b40d := ne 0x1302a4378836f6746361411037
def v6b40 := planBranch v6b40d v6b38 v6b39
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b40Ok : Consistent target raw 6 v6b40 := br6 (v:=v6b40d) (by decide +kernel) v6b38Ok v6b39Ok
def v6b41 := nd 10 0x95df26352819400 6 0x4d54500460bd3621910a0883ba6af280230db5b10c8050300dd37c1406302ded2c69c221202e0b18a7098b6f69632711090172732711700308000010c922a254412588004ded2c6221202c0b98a8098986694e271109017 76 0xfd62f4e59a5cab24af6faca74eea3825f8501eec9b880af7f51f4c126d994d9552ca9ba23a31d94e7333e175b5de4bed26ab4e59e34ff4f161
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b41Ok : Consistent target raw 6 v6b41 := chk6 (tab:=v6b41) (by decide +kernel)
def v6b42 := nd 10 0xaf6584bcca19400 6 0x13591406182fae88640321202e9aa8a008c17a6c491e141107776627127285427d5c802840002000000000001040000324482009003e24903d38a18a0883b26f42802605c5b90cc850441dc15350e118aeee88640321202e9aa8a008c17a6e431e1411077 76 0xff1ed4006c6155e72b1fedbbd9665780ad4af6fe546e248fd050954dffdf67de6eb38ba57edffdbd0ffb57d6455e709fdae3e786aae5857edf
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b42Ok : Consistent target raw 6 v6b42 := chk6 (tab:=v6b42) (by decide +kernel)
def v6b43d := ne 0xa9a8708c5767443201909017
def v6b43 := planBranch v6b43d v6b41 v6b42
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b43Ok : Consistent target raw 6 v6b43 := br6 (v:=v6b43d) (by decide +kernel) v6b41Ok v6b42Ok
def v6b44d := ne 0xb98a809896f695a271109017
def v6b44 := planBranch v6b44d v6b40 v6b43
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b44Ok : Consistent target raw 6 v6b44 := br6 (v:=v6b44d) (by decide +kernel) v6b40Ok v6b43Ok
def v6b45d := ne 0x8898873402722712c90168806cc000010c40000012001c493e7a62492a1e146
def v6b45 := planBranch v6b45d v6b37 v6b44
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b45Ok : Consistent target raw 6 v6b45 := br6 (v:=v6b45d) (by decide +kernel) v6b37Ok v6b44Ok
def v6b46 := nd 10 0x354bbe8a895c041c00 7 0xd0518350417e7b492a1d140974d54500460bf3d218f0a0883b82a6a1c23160dd10c80642405d3751401282f4e2866428220ee0aca8278837775433520140975b4080000001842040a9841048020013937a29c168884b9ce1cd8a00840800204000080002000008041150222006c4120706f46372c11097 77 0x409bf51fb7f04aebe07a013c06a0115927b89bf009b32f9b9c87cf3b818043cdd18483edbaee73ffc719ca03a117ea789ffad57dae8d0533830cff7bc0d574467f19258
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b46Ok : Consistent target raw 6 v6b46 := chk6 (tab:=v6b46) (by decide +kernel)
def v6b47 := nd 9 0x3f39497b28ca00 6 0x13c506f20702f692503c2802e04e1ee2943817b49271e140270565413c41c13ba19a900a04b82b2a09e20e09d11cd4805025c150d06a106fcf692523c2800e0ab28350837e7b49281e14017 77 0x20616cec1e8cab6789df030b670aa42701a6b2b8172c4fd54c26f60cbd40a4ea7d3b97573048b604e06446c15aca30435027027af20658d1593e
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b47Ok : Consistent target raw 6 v6b47 := chk6 (tab:=v6b47) (by decide +kernel)
def v6b48d := ne 0xa9a8350837e7b49271e14027
def v6b48 := planBranch v6b48d v6b46 v6b47
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b48Ok : Consistent target raw 6 v6b48 := br6 (v:=v6b48d) (by decide +kernel) v6b46Ok v6b47Ok
def v6b49 := nd 9 0x3f39497b28ca00 6 0x2a0c484f20aeee8a46a401202e70625129077774523420090270599469461c0bf24948f0a003a014334a10605f924a0785005c139152f106eae8a46a402812e4ac8a90883757452342015097 77 0x206e1dbb31e4994444650370ecb368f0eadf00a81b4051cf4001836e1e40d9fff169ee161acd82062d1a46fbe3a40b49d03168c035662c51acdd
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b49Ok : Consistent target raw 6 v6b49 := chk6 (tab:=v6b49) (by decide +kernel)
def v6b50 := nd 9 0x3f39497b28ca00 6 0x109c4a2520eeae8a46e401204e0a86835083827e49291e140076828c1a820c13f24950e8a04bb414609410609d10ce8805025ea0c484f20aeeeaa466401202e3262512907787452342015097 77 0x20807fb9d6a517f6409d03eba2d81c8e4f502b681f5a299cdd10af3c5d40dd98a71230b6f738b606e65c9e2f795ef21a5037218da5736ac1f722
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b50Ok : Consistent target raw 6 v6b50 := chk6 (tab:=v6b50) (by decide +kernel)
def v6b51d := ne 0x15b95e030c5777452342015097
def v6b51 := planBranch v6b51d v6b49 v6b50
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b51Ok : Consistent target raw 6 v6b51 := br6 (v:=v6b51d) (by decide +kernel) v6b49Ok v6b50Ok
def v6b52d := ne 0x9e2837903817b49291e14007
def v6b52 := planBranch v6b52d v6b48 v6b51
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b52Ok : Consistent target raw 6 v6b52 := br6 (v:=v6b52d) (by decide +kernel) v6b48Ok v6b51Ok
def v6b53 := nd 10 0xa6d944bcca19400 6 0x4dde5004c2c336218a060481bc599cd8a00840800204000080002000008041150222006c4130846f46372c1109704f141bc81c140a4948f0a003a6b2280c205e1d148e0802405d3591406102eee8a470401202e8060cd29017e7a521e1104017 77 0x20b40522b051b330a03d05698be242a5c4c988882437144f8470ebb733c117e3026fbe492a552a08bef317f0939601265041f8ff09eb43c690af
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b53Ok : Consistent target raw 6 v6b53 := chk6 (tab:=v6b53) (by decide +kernel)
def v6b54 := nd 10 0xaf6584bcca19400 6 0x137514013031ad8866428220ee0b98a7098586744327190901778d27127587027d5c802840008000000000001100000000008941309a2411433a218c8480b5418089e41609dd48d0802401c139152f10704e8a46a402812e4ac8a90883827452342015097 77 0x210564cdc9bce1a495ed075d1a98618024bebbc838b5a3b8b26103cb24c199c55d46917d4f890a0c14a1574d1cd5993cd060a4f8b7eff5de1c75
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b54Ok : Consistent target raw 6 v6b54 := chk6 (tab:=v6b54) (by decide +kernel)
def v6b55d := ne 0x15060227903777452353420097
def v6b55 := planBranch v6b55d v6b53 v6b54
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b55Ok : Consistent target raw 6 v6b55 := br6 (v:=v6b55d) (by decide +kernel) v6b53Ok v6b54Ok
def v6b56 := nd 9 0x3f39497b28ca00 6 0x1c0a304a08316e8866a402812e0bb1eb29438875433520140977028c12820c4ba219a900a04ba6f4280c60619f50c9c642405d37514012830ae2866428220ee9aa8a008c18a7a431e1411077 77 0x21313e1c9b9a5381eb1f097200e8a62080c64b784b8f960ca7155cb9fbc2472f8c0e3b44f9cac611b50067933966a95ed08aafc037b78ba9ddce
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b56Ok : Consistent target raw 6 v6b56 := chk6 (tab:=v6b56) (by decide +kernel)
def v6b57 := nd 9 0x3f39497b28ca00 6 0x1249196518310e8a470401202e90324b294788775234200900748186594a0c43ba919900480b91320aca30e21d148d0805425c1763d652871104866a402812ed051825083887443382509017 77 0x21bbf68043b040b9880f0d4f06bc5106249ebac86a7718f3b8cbbd04ea433c9034ad6fe350977e18cb88e19d7a331a89f0a817dcf252cd09cb5d
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b57Ok : Consistent target raw 6 v6b57 := chk6 (tab:=v6b57) (by decide +kernel)
def v6b58d := ne 0xb051915041887443342515097
def v6b58 := planBranch v6b58d v6b56 v6b57
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b58Ok : Consistent target raw 6 v6b58 := br6 (v:=v6b58d) (by decide +kernel) v6b56Ok v6b57Ok
def v6b59d := ne 0x9aa8a008c1857a431e1411077
def v6b59 := planBranch v6b59d v6b55 v6b58
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b59Ok : Consistent target raw 6 v6b59 := br6 (v:=v6b59d) (by decide +kernel) v6b55Ok v6b58Ok
def v6b60d := ne 0x15b94c908c5757452382009017
def v6b60 := planBranch v6b60d v6b52 v6b59
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b60Ok : Consistent target raw 6 v6b60 := br6 (v:=v6b60d) (by decide +kernel) v6b52Ok v6b59Ok
def v6b61d := ne 0x2539cd8a00840000000040000002000008041151222096c0000706f45382d11097
def v6b61 := planBranch v6b61d v6b45 v6b60
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b61Ok : Consistent target raw 6 v6b61 := br6 (v:=v6b61d) (by decide +kernel) v6b45Ok v6b60Ok
def v6b62d := ne 0xb61e4a1837a4a492d1e14017
def v6b62 := planBranch v6b62d v6b30 v6b61
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b62Ok : Consistent target raw 6 v6b62 := br6 (v:=v6b62d) (by decide +kernel) v6b30Ok v6b61Ok
def j7 := hybridNode acts v6b62 db126 6
theorem chk7 {tab : MapTree PlanNode} (h : tab.all j7=true) : Consistent target raw 7 tab := hybridLevel (T:=target) (raw:=raw) (k:=6) (db:=db126) (acts:=acts) (prev:=v6b62) (tab:=tab) v6b62Ok db126Ok h
theorem br7 {v l r} (h : j7 v=true) (hl : Consistent target raw 7 l) (hr : Consistent target raw 7 r) : Consistent target raw 7 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=6) (db:=db126) (acts:=acts) (prev:=v6b62) v6b62Ok db126Ok h hl hr
def v7b0 := nd 12 0x97e8416f75c955c4ef3d9293149000 10 0x2713693682ef3672733603d936db7ac681003530000000000000080d00004400004ca4802d12081d10cd484805025e1809c49ce17c9c9d96178f91a55a898ca44001e18d2412080100402401f89240d892643c28220ee4e8ecc4e4f344e2ecae3e7b9b5520d1512691000000a2620c008324482009007e24903d218f0a0883b13a138bb29399394281ac70b90965b44001c9ad2412240100c02401789240d886644428220ee9aa8a009016c43321e1b14110784d64501880ba2193900c8a0480c13a1b6938939bd39779a88da28901099d2c020000020504e3689044e8864e40321202e4e8f70f1af6e4ea4e2f4e5de8eb2a9211a69100072620a00880000894130d024113a21900c8a0480b93a3c693a9b6938bd39779ee6d548345451a44000002898828020000022504c3689044e88640321202c4e50ba4ea4e70b50ac4e27c02008a4150b259688120c69209100010501200b448206c4320140c09037 76 0x89d700c52a18e610d3b89c18282348fe5d4af688f1f3a1de5dc9954df8848b9d169748624af6883e8f393c2dd4af4f687d1f0f0879bac815bc87d0d74d5ea59dbebbc878b8acf3c67a83c049878a712c137199796498613e5ca7fb3128501e
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b0Ok : Consistent target raw 7 v7b0 := chk7 (tab:=v7b0) (by decide +kernel)
def v7b1 := nd 12 0x91e8016de5bd49038523e1d1164000 10 0x7444e29549528e458480d2201e37e80021924544a8800b80049bd14e0b4442405cc80c78c7474a006101400408000000004f40030c922a25440018e264de8a6e58221204e52663a8ea39900a20000008000000000900002512055ca0800800059bd14e0a4545044260a4cc751d4748041000100400000000048000128902ae5040040626cde8a6e522a28221305285265245204e55404080000202000000003a80219e481510a2000841266f463729141109747447217c03080000040000000007f40413c902ae5440055002cde8a70522a2212e52852663a8e8af258ca249001e30002008000000000fe8002792055ca0800a004d9bd14dca4544425ea32bc0628ee886684c402a28130ebd14061c1744334252015140982712ef36d52d27352a34a552491a0400bcc000000000400000340083100201329241014822744334252015097 76 0x8a5f9a8285e79e4edd58a5f989c9e84deb37068a1ebf1875f283d00b18a1ebdb46cf59eb1dd98a1da70a856c0d78cf28a1da5754cfc750d6b18a1da41143ff8fef3d989fc83ab9d996141a6989fc8358cb25d5f9ff989fb69b5a22fc7375f9
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b1Ok : Consistent target raw 7 v7b1 := chk7 (tab:=v7b1) (by decide +kernel)
def v7b2d := ne 0xebd14061c174433421201514098
def v7b2 := planBranch v7b2d v7b0 v7b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b2Ok : Consistent target raw 7 v7b2 := br7 (v:=v7b2d) (by decide +kernel) v7b0Ok v7b1Ok
def v7b3 := nd 12 0x8ed7c06936265394062d31a206d000 10 0x277a140639ade8a6e582a282213074673e7307404e402080800204000000002000019448157282002041226f46372c1411090183a34a94724aa27201040000010000000001200004a240ab9410011000937a29c168a888480c12f86382725bd14e0b45044240609c52a92a51c89ca800810500013c902ae5041244e024de8a705a282212e746afc8e463a4c9000e22000000000000000900002512055ca0800808049bd14e0b054442406137c9c55f91c89c2aa002c44000000000000001140004f240ab9410491300937a29c160a8884b9d1abf2bb98e939000c22202000000000000800002510055ca080080c4c9bd14dcb05444240616749c55f95dc9c8aa000c111010000000000004500013c902ae5041240e264de8a6e582a2212f3bd0a0c1cd6f45372c141109028 76 0x8a61cbe8ef11550dc068a60b53f078c3d57ed68a60b42bad82e6954ad8a60b425aeddad117d58a60b425aed9338e41e8a60b3a9cf1ca4ec8958a60b3a9cf182b694de8a60b245c61fbfce5bd8a60b245c61b464b2068a60b23fc77aed76106
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b3Ok : Consistent target raw 7 v7b3 := chk7 (tab:=v7b3) (by decide +kernel)
def v7b4 := nd 12 0x8aa77c6334dd34e2e11b906d000 9 0x341465d420dd10cdc848050240a1488dd89c89c4b84b98d251206902082080e4c010050e485070000020093e7a49291e151401752627252152051f2713663fa9a48b0b25102c2ca240a060000287242800002490649f3d24948f0a8a31be1bc1bb9bb17113913897322f011002c6881840820002898020021c9020002400789274f492543c2802c5da4e45d44e25d25c45cc5c28f93a13ac649449249204a30000000800000000800004392041c048007124f9e924a4785009937c1406382de9c64282212060310dc4e70210c84e258820804d34d025101f98000010c9020600612d88244de9c6422120602eee04e4edeedc6cc5cc4e27f256065124904124924902998020020c9020002493f89200f4923c280802d3bd0a031cd6f45382d151411098 76 0x8ac58b138a45e27fd3b8ac32d6791223e602b18ac32d67911dc4dcefa8ac21414c297882b51e8ac213be69875d453fa8a9bda12655baa85dac8a9ac06f3c659bc33ac8a7ba2d28ed5cf628df8a61cdced6747bd4af6
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b4Ok : Consistent target raw 7 v7b4 := chk7 (tab:=v7b4) (by decide +kernel)
def v7b5d := ne 0x13bd0a031cd6f45382c151411098
def v7b5 := planBranch v7b5d v7b3 v7b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b5Ok : Consistent target raw 7 v7b5 := br7 (v:=v7b5d) (by decide +kernel) v7b3Ok v7b4Ok
def v7b6d := ne 0x1d11389d01cf9cc161203488078c0800204000000003a800186491512a2002c41226f46372c1109017
def v7b6 := planBranch v7b6d v7b2 v7b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b6Ok : Consistent target raw 7 v7b6 := br7 (v:=v7b6d) (by decide +kernel) v7b2Ok v7b5Ok
def v7b7 := nd 12 0x9578ea7896284eb47e3191c306d000 10 0x13141bcc1bd2493920f0a8a00c4ef47824735e9249c8c785450061d55d5c9c8b989c4bc8c928124924101c180000200000000004000021c912000e492009204f49252463c2800eeaaeae4e44e25cc5e46004402400000e0c0000100000000002010010e48900072490049027a4928231e140172723662712e626828102004040080000000000001408028724683000248024913d2493918f0a80b8098a0de60de9249c7c7854500609c8d89d28b989c4b012492ca24824901e182000000000000004000021c91a0002093f81200f492523e3c2800e4e4e944e25cc6cc58892516494405a6200000000000000100800872448010824fe04803d24940f8f0a00b9391b09389731e696225324a249016980000001000000005000021c9120c42001f89200f4924e3e3c2804ed05182508374433821201409018 76 0x8ae1a134eeaec5287698ae1a101b06934a0cf98ae092231954851e0e28ae087aed90cad1b8068ae0875e877325de2f98acc5074b40c6bf52ca8acb41961cf7bc726b38acb3721dcafe46fdd78acb36cb8c718ada4138ac58c77934260727f2
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b7Ok : Consistent target raw 7 v7b7 := chk7 (tab:=v7b7) (by decide +kernel)
def v7b8 := nd 11 0x2d2537995175f83834446d436800 10 0x2e23762722712e62c0c30d100809cc0000004000000002010110e491070020024493a7a492c1e140201775e8a030e1ba219c13100a0480c3af4501870dd10ce094805424061d7a280c386e886704a402812030ebd14061c37443372620150901875e8a030e1ba219b92900a8480c1389b6b11139b109779b600ae3288002c30000000004000000d05084000804cac984212089d10ce094802405d37c1406382de9c6c4e2822120310e44e50e24eb0204e24e70de88b5dad5c8db44001d98000010c9020200112c88244de9c6c4e221202e9be0a031c16f4e3227171109018 76 0x8b0521f2eba78d245de8ae9f6db055bd9cb8918ae9f68e318d8807af98ae9f68832e84e83e218ae9f57cfb042e312918ae9f52a2890a2e98218ae8dce509f23fc14218ae6dbcc5a331a6a1088ae5c229313d0ba77088ae258ddf333da00d08
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b8Ok : Consistent target raw 7 v7b8 := chk7 (tab:=v7b8) (by decide +kernel)
def v7b9d := ne 0xb98a709cd6f4e3227131109018
def v7b9 := planBranch v7b9d v7b7 v7b8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b9Ok : Consistent target raw 7 v7b9 := br7 (v:=v7b9d) (by decide +kernel) v7b7Ok v7b8Ok
def v7b10 := nd 12 0x9a687976f7025db56e425301188000 10 0x26f8280c705c538c89c5044240609c89d60409c49ce1ccd324b36471b44001c18000001c9028400116d88244e29c644e221202e4e8f344e2ecae3e581a48a240426b4d008124483009007e24903d21990f0a0883bcef47824735e924b08c7850040209c89c4b9872022002c40000400000000001008088724c80039248224813d2496118f008038238a59e615e924b07c7850040222289ca2162109c4b98b88fe24d2aa24946c4ca24902818000021c902000240038927cf49254523c28c4e4c28c266cc4e2c246ec7f5513401011980200a1c90a0e00092408034f4925a3c2a2802ea444e4c16c144e2a3a6ecc128893f571a2480b0c8000000000000002010010e481070004920493a7a492c1e151401761560e60d61461336627227137661255986753214436252243211021101ad0010110e491000004924493a7a492d1e14016 76 0x8b3450463fb44d029088b3336a316be3e3ff088b25212057955475dce8b23a0579b74b4fd2c68b2286b4727ea63a8c68b0e4fca9f17ec518978b0885009e5224313fa8b063c1df1a43664cf68b063b9c133df4bc0de8b052274ca08ee1e61e
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b10Ok : Consistent target raw 7 v7b10 := chk7 (tab:=v7b10) (by decide +kernel)
def v7b11 := nd 11 0x6419f923e113b5690b6cad800 9 0x1393a51b117313896025a249241016982000000000000004000021c9120002093f91208f49262523c2800ec1cc28c1ac26a44a3a4e26ecc249876541321100b10010110e491000004924493a7a492d2c1e1401705cc5384e6b7a7191613888480c02e629c2735bd38c8ac9c44240613551401182d8866e643c28220f002628379837a492f291d15140989de8f048e6bd2497148e8a8a04c1bd1bd9394692921741b2938a37fa831a2084406660000000002000001000008724880000001e648f3d2497148f0a003b96ba2b07306a911731baa3408000098c0000000000000042010110e491000004924401a7a492d281e14017 76 0x8bb29432b7721097d6f8b8ea19527e3ba036de8b6aa5b0e466e0833c88b5c201b67d68f2b87b8b58c83df789bc33af68b4c5f4b68d5edbb8e98b4c5ec98036a8029d18b4ba31b32982b3663a8b4b88ec657bb324d76
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b11Ok : Consistent target raw 7 v7b11 := chk7 (tab:=v7b11) (by decide +kernel)
def v7b12d := ne 0x1392ac2ab938aab1614926804080a8c480010e49150082001c493e7a492f291d14097
def v7b12 := planBranch v7b12d v7b10 v7b11
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b12Ok : Consistent target raw 7 v7b12 := br7 (v:=v7b12d) (by decide +kernel) v7b10Ok v7b11Ok
def v7b13d := ne 0x60c60e60d60b60a36627227137660955986753214362512432110211019d08000000000000002010010e485070004924493a7a492c1e15016
def v7b13 := planBranch v7b13d v7b9 v7b12
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b13Ok : Consistent target raw 7 v7b13 := br7 (v:=v7b13d) (by decide +kernel) v7b9Ok v7b12Ok
def v7b14d := ne 0xd18591508374433721201509018
def v7b14 := planBranch v7b14d v7b6 v7b13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b14Ok : Consistent target raw 7 v7b14 := br7 (v:=v7b14d) (by decide +kernel) v7b6Ok v7b13Ok
def v7b15 := nd 12 0x84471f5d849d4302f91e917c10f000 10 0x9be18e31c96f52342915141109845f45e45d45c27201040000010000000001fd0004f250ab9610018c00737a99a148a8884baee15394baeda2ea2e1ac688048c0000020000000003a80009e4a1572c38030012e6f53342914110974852975db5da5d92c8d1009180000140000000007f40013c902ae5070060025cdea468522a2212e9aa8a031016c52371e14110401880478f80127127f52aa80d10100000000000000452403049020c0c493f09200d8a46e3c220802eedef1e4e6f184e2581b25144901398830022c9420808493e09200f4a43c28220802e08e28879837a492f2e291d140984df05018e0b7a71b938a088480c409939939138b88972e3451240098c800008e48153282892841226f4e37271109017 76 0x8cb2789c57f1eb1f7818cb162218c5d2132e598cb1621b8db7e7af1818cb15ef92efbdc5cd818ca841033d4fe8a27d78ca727601459d9dfdd78c7499e59d5b80e4aaf8bd4d4ff0a505311ed18bd0f06c293762c74198bcfd6c900415404a19
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b15Ok : Consistent target raw 7 v7b15 := chk7 (tab:=v7b15) (by decide +kernel)
def v7b16 := nd 12 0x9238b675d60a4a53211f818b11e000 10 0x254c548462bd2917148e8a8884c3af8501870dd148d0805450240614f94a14e09c54e94c8d1551344001218000010000000000680102040002e5048240985ce8a468402a2812e6fa7067044e27006fe6b1308a201e30020000000000000d05004480845cb0800c12099d148d480502405d4a0e0ce089c4bc94e14c8fac0d1651012180000100000000006828063e0002e5040060105ce8a468402a1202ea78a76a50a704e2a6ea6478b354a2a44d100000002598000010000000000680002040002e5048262905ce8a468402a12c5dc4e25e85e44e4003080082000000000003400810f021172c200104c2e74523420140902775e8a030e0ba219d1a100a8a04c3af45018705d10ce4d08054502609c550cdb55089cd500d54db7634080a4d4000102000132a200144c3e74433a342014097 76 0x8d443c3965c64ac21a18d408130751d2ed78018d4081307518b55444a8d3f68ad73b62cffb728d3f678d4c272014e018d3f678d4c22a691a4a8d3f67874d824dbc94a8cdfe689aa11d4eb4698cdfe52593e866448918cdecce082768ca4d91
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b16Ok : Consistent target raw 7 v7b16 := chk7 (tab:=v7b16) (by decide +kernel)
def v7b17d := ne 0x9be18e31c96f533429151411098
def v7b17 := planBranch v7b17d v7b15 v7b16
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b17Ok : Consistent target raw 7 v7b17 := br7 (v:=v7b17d) (by decide +kernel) v7b15Ok v7b16Ok
def v7b18 := nd 11 0x294cbc73acc1109b428e36836800 10 0x1d7c280c386e8a4644c402a12030ebe14061c3745232252015090182c55932751c8031000500000000000048240308902a01052030800cd8a66e5e523a221315994c809856c53372e291d110985a627514010810410000000000048200308802a01040030b64cd8a46e5e523a22130ebe14061c37452342120140900875f0a030e1ba291990900a0480c3881645420dd148c884805424061d7c280c386e8a464424028120513be1e091c37a522f291d1511098 76 0x8d7deb88413a59757398d7deb356ec6ce2dcc98d76cd58241ff4c87e18d76ccd63b80af0f8c98d76ca2fc6beaff27098d59a5e2c3d00b500038d598244e9e35e51e2b8d598124cf20e01c69a8d59811ed07c0dc41e38d443cbb4e65907b0b9
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b18Ok : Consistent target raw 7 v7b18 := chk7 (tab:=v7b18) (by decide +kernel)
def v7b19 := nd 11 0x724c03379e6b6052c5d836800 9 0x1d4af71498e4002880008000000000002400009448157282802000066f5337291511090183a945d2931c80051000100000000000040000128902ae5050040024cdea66e52282212030752bde52639000a20000020000000000900002512055ca0800808019bd48e0a45444240617bca4c50020810101000000000048000128902ae5040040624cdea46e522a2212030eb154061036f52372914110902845d49b1680511e0082192055cb8a00e20019bd4ce0a4442405ca4d1757ac74a900f200020000000000008a0002192055cb0a00e00499bd4cdca4442405cb18a4c5802081100404000000004700430c902a21c40030e24cdea46e52221204eebe14061c374523425201409008 76 0x8d9fed9612bdfce50818d9fed901418c3613a98d9febd1be599d2d2818d9fea6db55cb80efa98d9fea67b6b7e5b6af28d9ed550f41f99bcc818d9ed3eceb22b49e9a98d9ed0c48dc1d6f40f28d7e0ff36375f961632
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b19Ok : Consistent target raw 7 v7b19 := chk7 (tab:=v7b19) (by decide +kernel)
def v7b20d := ne 0xebe14061c374523325201409018
def v7b20 := planBranch v7b20d v7b18 v7b19
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b20Ok : Consistent target raw 7 v7b20 := br7 (v:=v7b20d) (by decide +kernel) v7b18Ok v7b19Ok
def v7b21d := ne 0x13be1e091c37a522f291d1411098
def v7b21 := planBranch v7b21d v7b17 v7b20
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b21Ok : Consistent target raw 7 v7b21 := br7 (v:=v7b21d) (by decide +kernel) v7b17Ok v7b20Ok
def v7b22 := nd 11 0x3afef2d0b86291bee57263036800 10 0x4df05018e0b7a99b960a088480c26f8280c705bd48e0b454442406097c31c1392dea4705a2822120309be0a031c16f52382c1511090184df4e349b3a32754aa00304fd0004f240ab9410490200137a99c16888480ba6fb2d24d9d193aa55001822000000000000000fe8002792055ca0824810009bd4ce0b0442405d6759697ace8c9d52a800c111010000000000007500013c902ae50412408244dea66e58221202ea28ce6ce47464e94004080000080000000003fa0009e48157282092070026f52382d11090174134123a31c8031011004080000000048000328902ae5040040e244dea46e582212040309b60a231c16f533829151109018 76 0x8de2fbc4963479bd1d68de2fa881edb9531cc68de2fa8220365badfee8de2fa06407553890ae8de1e40754a191c16c68de1e385763b5018aae8de1e2216d3e6afa7d68de1e0def7404ceb5ee8de1def90fe206d32d68d9feefa1bbae203359
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b22Ok : Consistent target raw 7 v7b22 := chk7 (tab:=v7b22) (by decide +kernel)
def v7b23 := nd 11 0x3c161d9b31b16f9b428e36836800 10 0x18f89c54dd8e0e098e4d5ca63491202730000020000000000d0500c7c0005ca0904810019d148e080542405d4f98f89c54e98e0e098e4f74b1a48901218000010000000000682802240002e5048240904ce8a47040281202ec58a74a7cc6270458c008800d981010100000000006829023e0002e5048240984ce8a46e402a1202eebe14061c57452372014090201863063e64053763927138263846fb2b0c0000022cb440906000004000000000120810810000b951209c24133a291c100480b1c1201138a0093da403880880200000000002410210a021172e200384c267452372009020176828cba861ba219c1b92900480c26f8280c705bd4ce0b454442406137c1406382dea670582a22120309be0a031c16f53382c141109018 76 0x8e2df465db806761f4a8e2df45fdcdb2dde2728e2df301d2838243c728e2df2fbd3e3296eb728e2cdabcb3e51f1b8728e2cd958aaed1aac1728e0aba9bfcdf0a084218de2fdb07c3cda07d9e8de2fd2e9dd6985f1868de2fd289f315edb4ae
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b23Ok : Consistent target raw 7 v7b23 := chk7 (tab:=v7b23) (by decide +kernel)
def v7b24d := ne 0x9be0a031c16f53372c151109018
def v7b24 := planBranch v7b24d v7b22 v7b23
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b24Ok : Consistent target raw 7 v7b24 := br7 (v:=v7b24d) (by decide +kernel) v7b22Ok v7b23Ok
def v7b25 := nd 11 0x332df899f1898daae28e36836800 10 0x1d7c280c386e8a472684028120109ac8a030c17452383320140901863063278077f27c20184000004000000000120810810100b971209c20033a291c19900480bb41461d4105d10ce8e4d080502622314f49c4e02234b116922003c60040000000000001a0000810108b961000826173a291a9a100a04bbaf45018705d10cf4d08054502609c4da0bbcdb89ce240d54db6dd81a0406460000000000000101a00008900009949005a24143a219e9a900a04bbaf85018715d148dc9480240402109c4a25316e8a46e424012020109ac8a0310174523820151409018 76 0x906171c02c3889abeca906123046f7a7077fca90600961468461b55ca9000d7196131a83fd918f72baefe0421b9494a8ee9710d4183730e8228ee8588a401c7136b938e6b81c4c0e0c650e5a8e4717b4213ad83f82b8e2f0e090476762494a
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b25Ok : Consistent target raw 7 v7b25 := chk7 (tab:=v7b25) (by decide +kernel)
def v7b26 := nd 11 0x70ab210a17d9b428e36836800 9 0x3953949393941389731f11f6c9461d6264a203830100000000000000804004310000004020f02469e92924a0785005cfa0f9cf909c8f8cb909c4f891f3663b0b4400b4c0200000000000002000010c40006012001c493a7a4a49271e1402735535435227233f34f2713ea928d128809cc0080000000000002080010c40051292001c493a7a4a492a1d140972713a08b18af2720104040010200000000100000ca240ab9410000209937a3229b960a0884c1ce1389d0458c56163489200078c08002040000000022800186491512a2000c71326f4645372c110974d54500460b624a1990f0a0883c3af8501870dd148f4d080502402017314e139ade9c7c644e22120309ac8a030c174523837201409018 76 0x9de664765491c8d06859de6642004536f3acc19de6114613ed676a5659bfa72eaa9a389261069bf9594780ad7a637069b5ae0468818ef17d3d926afda7d9d39675e5b924ddc1e060da310513914fd216cfc7f825272
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b26Ok : Consistent target raw 7 v7b26 := chk7 (tab:=v7b26) (by decide +kernel)
def v7b27d := ne 0x18c18f94f94ea8c18e0e098e51f4a63448084c08000800000000024102102000172a241284c26745238372009017
def v7b27 := planBranch v7b27d v7b25 v7b26
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b27Ok : Consistent target raw 7 v7b27 := br7 (v:=v7b27d) (by decide +kernel) v7b25Ok v7b26Ok
def v7b28d := ne 0x9ac8a0310174523720151409018
def v7b28 := planBranch v7b28d v7b24 v7b27
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b28Ok : Consistent target raw 7 v7b28 := br7 (v:=v7b28d) (by decide +kernel) v7b24Ok v7b27Ok
def v7b29d := ne 0x1d4a2e9498e400288400009448157282802000066f533829141109018
def v7b29 := planBranch v7b29d v7b21 v7b28
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b29Ok : Consistent target raw 7 v7b29 := br7 (v:=v7b29d) (by decide +kernel) v7b21Ok v7b28Ok
def v7b30d := ne 0xecc4e44e64e2e2e58db25b2494400c0d69201964a10204200f049206c52321e1411077
def v7b30 := planBranch v7b30d v7b14 v7b29
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b30Ok : Consistent target raw 7 v7b30 := br7 (v:=v7b30d) (by decide +kernel) v7b14Ok v7b29Ok
def v7b31 := nd 10 0xf5768bee8e885b451cda1b400 10 0x137c1406382dea09c644e22120300b61f1a1c57a4a492c1e140100805b0f250e2bd2524968e8a0480c12a629c2315e92924b074542406016c3e3438af49492583a28120500be1e4a1c57a4b49291d140900805f0f250e2bd25a4940e8a0480c02f87928715e92d249c7450240a003c3c94386f494924e3c2a2803001e1e4a1c37a4a49291d1514098 76 0x9e47c5e488a0d995f709e297d1f16f9d0b21459e291fa61b6346e0a1c9e291f2a3ba23ebbadc9e291f243cfd6c636259df2c167e1e0564b1789df2b6f3a1987e4889c9df2b69d515a24b2ed89de77dc92bee5055b789de72a98e2781d9f2f8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b31Ok : Consistent target raw 7 v7b31 := chk7 (tab:=v7b31) (by decide +kernel)
def v7b32 := nd 11 0x3b9e0fb454d6643c76b49b4a0000 10 0x46d3aa93946ab9546a1389e592b1289a0405e600000008000000010000086002800202498248f3d2da4948f0a003baf3ad3953aa9391389b75b6c87034405e600000008000000010080086008800202498248d3d2da4940f0a00b82017914315e96d249c785008061c07b08a106f4b692543a281203004b1ee29057a5b49291d14090282710800016000000000000010000042240a89410016389937aa229b96088480426f8280c705bd4d10dcb044240613ad3949c56809c804100000128982ac5040050802cdeaa8a704e28221309d6b004e64e44e402080028040000000002000009448156282000a40166f5545372715110984eb5802715a02722c68803cc0020000000000002000009440156282000841366f554537271411098 76 0xa17c6f7266a2c58777aa17c64fe265aed84e9ea17c64a7d6210d72891a17c11cde5bb05a2135a17c11778caadabc0119f7c01b0fa4d8a92a869f7b42e4f5f6056b12e9f3a06e1810ea25f8919f3a058376b6f6c52919f3a057d7811bd415b9
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b32Ok : Consistent target raw 7 v7b32 := chk7 (tab:=v7b32) (by decide +kernel)
def v7b33d := ne 0x4be0a809c56f544537271511098
def v7b33 := planBranch v7b33d v7b31 v7b32
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b33Ok : Consistent target raw 7 v7b33 := br7 (v:=v7b33d) (by decide +kernel) v7b31Ok v7b32Ok
def v7b34 := nd 10 0xf5768bee8e885b451cda1b400 10 0x1c07b12a082f4b69254523a281309ab0a030c37a5b492c1e14010084d42501860bd2e24968e8a0480c26a1280c305e97124b07454240613509406182f4b6925a3a28120309a84a030c17a5b492c1d15090184d54501860bd2e24938f0a8a00c26aa280c305e96d249c785450062b62840620ef4b892523a2a281315b142031077a5b49291d1514098 76 0xa1c282b9c175a1a8011a1bf7da6e8c2f56695ea1bf237f19ac6bab30da1bf230339eb63863cda1bf202ded2c6b95235a1bf1fb20d6b63702f5a17d81a22a377520469a17d7e50fdb7750a391a17d2e71e0c14269be9a17d2b20b4414253b11
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b34Ok : Consistent target raw 7 v7b34 := chk7 (tab:=v7b34) (by decide +kernel)
def v7b35 := nd 11 0x5649ef22a0eab228e36836800 9 0xae1eea1c57a5f492723140100800f0f250e1bd2fa4938f0a8a00c02f87928715e981249c78500402017c3c9438af4be92523c28020111c0eab1be4e51ba4e26b688ac681248203630000000000000002800004380000004126732441e97d24a4785001dca1d55dc4d989c89c4d6d492aa32004406c6000000000000000500800870000000824ce24883d2fa4940f0a00b82f87928715e97d249c78500806137c1406382dea6a46e582212030e0158951036f535237291109018 76 0xa5a1fd8ff1b43efe7a9a58dc3b1a0af29fc61aa58d18060bcf4f0637aa58cb4d3099ef3fcdbaa58cb4d3099a7a79a03a58caa5ec952a277127a58caa087918c264b1aa2fde62980b2dee85d6a2bad7f4fe97288c7a9
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b35Ok : Consistent target raw 7 v7b35 := chk7 (tab:=v7b35) (by decide +kernel)
def v7b36d := ne 0x9be18e31c76f535234291411098
def v7b36 := planBranch v7b36d v7b34 v7b35
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b36Ok : Consistent target raw 7 v7b36 := br7 (v:=v7b36d) (by decide +kernel) v7b34Ok v7b35Ok
def v7b37d := ne 0x805e450c57a5b49291e1401008
def v7b37 := planBranch v7b37d v7b33 v7b36
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b37Ok : Consistent target raw 7 v7b37 := br7 (v:=v7b37d) (by decide +kernel) v7b33Ok v7b36Ok
def v7b38 := nd 11 0x2ca527975135f037360ca648f800 10 0x409939939138b8896497194512400b8c000208e481532a2892840026f694e271109017980b21bc41b633a39a8e8a0882c4c0590de20db19d1cd47450440e13551401182d8cc86643c28220f0e0158250417a6249322a1d14098058c5384e5b7b1a71913888480c02d87a68715e98924b874502402003c3c94386f4c492523a2a281311ca6f51c84e45d11364e27db609ab182510407260000000020000001000008620000008041e448f3d3124948f0a003c4f1a913944d9a79389ad4928c12880a8c080010c40054092001c493e7a62492a1d14097 76 0xc7ddce8ca56a2b17161c3b53a69a8a5f30bcfcc3b53a69a88c56df37cc39c77083f493fb4915b113c23e52f5af156b0afe54630244b0d18840af23b2da6e042b3a001aee1ae12a848da69b54aee0f2645aaa5d9d7bdaee094bfd9be2434dc1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b38Ok : Consistent target raw 7 v7b38 := chk7 (tab:=v7b38) (by decide +kernel)
def v7b39 := nd 12 0x9d78977276074f83e92da19a06d000 10 0x16d53ac9c56789d2014400000000008000010000042060ab841048020013937a29c138a8884c2c318b2cfacf1391634401e604040000008000010001042040ab841048028913937a29b938a8884c1a51a49389a41a31a213a9e4949ac8ca4405e60000001000000001a08000900088049000a241b3aba219a900a04b9cdbf99388f200e404000000200000010000040208a811104b618903837a29b9608848043f99388a00840800000000000042010009041154222096c0120706f44372c11090184a72711401080000000000000084020012082aaa45412d80000e0de86705a22120307b64e228021020008100200000084c002410455088801b10481c1bd0cdcb044240a0e78e749c4e689c8b1a200f30000080000020000800082510055ca8801a10481c1bd18dc9c50442612a0e749c52989c8041000000000800000040004128806ae54412d00000e0de8a704e2a22130d185965081706f4537271511098 76 0xff94ac15aaf6689a0f9ff94aab1a1f9837be21ff93e6dfbe06675ae95ff7bbdd63434c90edbfff7b60ee1ad516ae38fff7b5fd4cd09ac47b6eff7b5deee5a6ecac49fff39c1798a95c63c10bff39bfe452262dd0acaff39be80492948b27f2
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b39Ok : Consistent target raw 7 v7b39 := chk7 (tab:=v7b39) (by decide +kernel)
def v7b40d := ne 0x9be0a031c16f694e27141109018
def v7b40 := planBranch v7b40d v7b38 v7b39
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b40Ok : Consistent target raw 7 v7b40 := br7 (v:=v7b40d) (by decide +kernel) v7b38Ok v7b39Ok
def v7b41 := nd 11 0x362e58bd75fa88c02666890a2800 10 0x153504f18aeeea86644028120515b95e0310778744334201514098adcaf01883bbba219a100a8a04c02b2a09e315ddd10cd4805024060079522520aeee886684028120512befe62802102000000000000008000c6102054c2082401c489c9bd14dcb0442402129d2a850042000184a042ab8450481200139b7a19c16888480c3f99d00a0084080000000000000200031940815708209004122726f44372c11090184a74aa2711c803100006128302ae30412008004e4de86705a2212030beaa944e26904ea5e1688050c000002000000000201002100001028240200c3e75744334201514098 76 0xfff1a088676003032d1fff08c39c0415037569fff079bbf991f68e951ffef6138f82f6e3a079ffef6012d1fb8ef6e51ffd6aa078d0503d83eeffd65fdaf934ca58c0dffd64d1f73a551779beffd64c0625d9e71119dff94ff62bf6d6932b24
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b41Ok : Consistent target raw 7 v7b41 := chk7 (tab:=v7b41) (by decide +kernel)
def v7b42 := nd 10 0x368bee8e885b451cda1b400 9 0x4aca9708c5787443372015090184d64501860bbba219c100a0480c12b2a5c2315ddd10cdc80542406260a486f106f8f486543a28221308050cd28c17e7a431e1411040186828c12841baba219c100a0480c12b22a02315d5d10cdc805424061a0a32ea106eae8866e4028120500a868278c577754334201409008 77 0x100ddfe0b1dac1d26d91806ef675b0aa378c3bcc0377ae355bf30df85e60192c314cf9c9ff3649009e035007bee080ef6804139491397f0de4a640209c4d07360d888d320104e25c3c66c793d2afff1c54c5ab4008f0f1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b42Ok : Consistent target raw 7 v7b42 := chk7 (tab:=v7b42) (by decide +kernel)
def v7b43d := ne 0xaca8278c577754333201409018
def v7b43 := planBranch v7b43d v7b41 v7b42
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b43Ok : Consistent target raw 7 v7b43 := br7 (v:=v7b43d) (by decide +kernel) v7b41Ok v7b42Ok
def v7b44d := ne 0x3262502949736f4537271511098
def v7b44 := planBranch v7b44d v7b40 v7b43
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b44Ok : Consistent target raw 7 v7b44 := br7 (v:=v7b44d) (by decide +kernel) v7b40Ok v7b43Ok
def v7b45d := ne 0xb61f1a1c57a5f492c1e1401008
def v7b45 := planBranch v7b45d v7b37 v7b44
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b45Ok : Consistent target raw 7 v7b45 := br7 (v:=v7b45d) (by decide +kernel) v7b37Ok v7b44Ok
def v7b46 := nd 11 0x23cb685f6a39109b428e36836800 10 0x54a2712751cc8051100000000000000060000400000245048042187d04e88668402a2813112a6924e31284ea592946922480a0d41000020011209200144c36827443352014097054341a862bf3da4938f0a008043414621420df9ed24a4745024021a0a306a106fcf692503a2812030d0519650837e7b49271d14090286828c1a840c13f21950e8a0884c441490de20e09e90cbc745044260150d04f106eee8866a684028130d0518350817e7b432a1d1411098 77 0x2051185d5d01403f35790287aa67e6a30021e2d813813ac681366abc58c09bf50a21ac26a840c604df93688cd1853ceab026fc95df62a6908d918130cb01751e2e5f768c0918360f9bca384df02044566f6c976b99dca300e6254e2e5b7286e35
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b46Ok : Consistent target raw 7 v7b46 := chk7 (tab:=v7b46) (by decide +kernel)
def v7b47 := nd 11 0x371e76aab0557a1b428e36836800 10 0x254c548462baba2919100a8480c02662a5e315d5d148c88050240a13ad3b9394748041000000000200000040000128106ae1041201800ce6dea6704e2212030ca6b3e9dc4e4bd858d10079800100000200000040000128102ae1051200824ce6dea66e4e22120309d6cd29ca3a40208000000001000000200000940c15708289004002726f533827110901839e59f6692725ec2c68803cc080800001000000200000940815708289004122726f533727110901804f141bca2c0bda4938f0a0080402a1a09e31609dd0cd080502402109c4a05292e0dea6704e22120309b98a8098b706f5337271109018 77 0x2062cce7ec61cc2ccfe90316673964698f0e33d818af7e312ba384889cc0c57b98871de2dcb986062bb7e2a4331a92d930315da8d491ca82b3f18185b38552134dbf23140b9623520d4265582260575df7ff292a50013502baee5bf04c6d61dc2
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b47Ok : Consistent target raw 7 v7b47 := chk7 (tab:=v7b47) (by decide +kernel)
def v7b48d := ne 0x84e2502949706f5237271109028
def v7b48 := planBranch v7b48d v7b46 v7b47
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b48Ok : Consistent target raw 7 v7b48 := br7 (v:=v7b48d) (by decide +kernel) v7b46Ok v7b47Ok
def v7b49 := nd 11 0x2d053398d165f62a028e36836800 10 0x15b95e03107777452342014090084d5e501860bc3a2919100a8480c26b2280c305ddd148cc8050240613579406182eee8a464402a120315060227947777452342009010088ca8ff7352718fb2d2325248808cc00000010000000020000302030102c241344c2e77745234200900778b78a738273789271356e30892004860000000800000001000108901808161209a24133bba2919900480bd418089e51dddd148c880240806100a19a510702fc924e3c280201009c8a978c575745234201409008 77 0x206e40cad23c433ebf150371f41663e2486b23981b8f15c5bfab67bed940dc7866274cbbb0988606e1d966d1e1096d2830370ecb368ec0b3358a81b8648ac77faf1a9d940dc31fbdd6721caac8606cffedeaef3315a5a703168bfd57bd8c9a15d
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b49Ok : Consistent target raw 7 v7b49 := chk7 (tab:=v7b49) (by decide +kernel)
def v7b50 := nd 10 0x368bee8e885b451cda1b400 9 0x9ac8a030c377745237200901008ad8a648483bdbd29168e888480c1d38634a525ede948b07444240a1c02b12a102f6f4a4543a28221304a98a908c57b7a52291d151109842712894a4baba291b9004808043414621420e09f924a4745024021c02b04a10304f492543a2822130d05187508382744339201409008 77 0x1045f7827ef4ce6e57b282260c99a64bc9bf6ca4113062c5b8c6e406676081448ecdc2f85965bb040a242613ac6a3d6708201fee75a942cc4cc2c0fad13750a461364336071b0dc534006c80f810376613832996e393ad
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b50Ok : Consistent target raw 7 v7b50 := chk7 (tab:=v7b50) (by decide +kernel)
def v7b51d := ne 0x1506022794777755232200901008
def v7b51 := planBranch v7b51d v7b49 v7b50
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b51Ok : Consistent target raw 7 v7b51 := br7 (v:=v7b51d) (by decide +kernel) v7b49Ok v7b50Ok
def v7b52d := ne 0x998a978c575745233201409018
def v7b52 := planBranch v7b52d v7b48 v7b51
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b52Ok : Consistent target raw 7 v7b52 := br7 (v:=v7b52d) (by decide +kernel) v7b48Ok v7b51Ok
def v7b53 := nd 10 0xf5768bee8e885b451cda1b400 10 0x116c73a4e316a4e458d10079800004000001000040004128802ae54400d0826108de8c6e4e28221304be0a80985846f45372715110986830c428a0bf3d2915148e8884c26a1280c305fde948b47444240613509406182fcf4a45a3a2212030d0618351437e7b52281d11090186830cb28a1bf3da9138e88848140898634a525fde948a4745444262b62840620efcf4a4523a2a22130d0618351437e7a522a1d1109018 77 0x20a4f190cb1ea17d8e770527898d17888e62e2282560a11ea19e3604f0c12a3057af84af72fb760951632fffd5215b80b0467a7242bf8655df258233d366eddd05e42b0c119b3146149e5229ee608cd79158dfeced89c30465a337f8792abab05
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b53Ok : Consistent target raw 7 v7b53 := chk7 (tab:=v7b53) (by decide +kernel)
def v7b54 := nd 11 0x24bc2a5f6a39109b428e36836800 10 0x7028c12841c4ba2199900a0480c3814609420e25d10cc88050240a149d5209c49d49ca014400000000000002012000108000088412090a612443a219a100a8a04c3814609420e21d10cd48050240600993d6520b10e886684028120509aa8a008c1856c43321e141107804e454bc62c13a291a100a048043418621450e09f948a4744424021c02b12a10304f4a4543a28221304a98a908c5827a52291d1511098 77 0x212e39bfb2983725b25d0971ccd77b5a689fce684b85a190f6518ad213425be6ebc759ea416d3a12df3511ee67938524d07d737aa6f5179ac10d830527c2c02d12b087ac178c8934a0849e622760b0b2a5653f15a066f3058594dacf8d547570c
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b54Ok : Consistent target raw 7 v7b54 := chk7 (tab:=v7b54) (by decide +kernel)
def v7b55d := ne 0x3f99388a00840800000040000002000008041150222096c3130846f45372c1109008
def v7b55 := planBranch v7b55d v7b53 v7b54
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b55Ok : Consistent target raw 7 v7b55 := br7 (v:=v7b55d) (by decide +kernel) v7b53Ok v7b54Ok
def v7b56 := nd 10 0xf5768bee8e885b451cda1b400 10 0x55952e118b10e8866e402a120300bca912905887743342014090083828689440c43ba199900a0480c2c14645420e21d10cd094502402160a322a10710e886664a2812030b051915083887443322515090187028c12841c5ba219a100a048043814609420e21d50cd0805024021c0a304a10712e88668402812010e05182508388754333201409018 77 0x214bc4c06f869fc9389d09cd7a1bba10c8b69f384e6ab3ef0120ddc40dc26502a66fb147e486d61327cdf7c9b0e527fbb0993e5dbca15f45e84c84c4f7df5b4f2b51e4f425c7ff09ffb0ed6af1a12e3e336dd5ccc5760d0971dc24a5ff8e5c9ee
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b56Ok : Consistent target raw 7 v7b56 := chk7 (tab:=v7b56) (by decide +kernel)
def v7b57 := nd 10 0x368bee8e885b451cda1b400 9 0x90298e29c77e7a5352291d110984824659481c43a291b900480804240c32ca60e21dd48c88024040200993e6520b10e8a468402812010903cd32881887452332014090184902659440c43a2919100a8480c3814609420e22090cd0805024021c0a304a08310e8866a684028130d0058250c588744337250901008 77 0x11981aa121039d7e9ce186efd94f0a4290d8943c353b87e176c703a9b0e19e481996e34a9834bf0cf21d2edd2da7c388786790e07613594c707b431970d2aa2235086d7a1745dbe313e72f3524d0a817c6b1c2fec819dd
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b57Ok : Consistent target raw 7 v7b57 := chk7 (tab:=v7b57) (by decide +kernel)
def v7b58d := ne 0xd05182508388744338201409018
def v7b58 := planBranch v7b58d v7b56 v7b57
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b58Ok : Consistent target raw 7 v7b58 := br7 (v:=v7b58d) (by decide +kernel) v7b56Ok v7b57Ok
def v7b59d := ne 0x4b1eb298588754332201409028
def v7b59 := planBranch v7b59d v7b55 v7b58
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b59Ok : Consistent target raw 7 v7b59 := br7 (v:=v7b59d) (by decide +kernel) v7b55Ok v7b58Ok
def v7b60d := ne 0x80618d29497e7a52291d1109028
def v7b60 := planBranch v7b60d v7b52 v7b59
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b60Ok : Consistent target raw 7 v7b60 := br7 (v:=v7b60d) (by decide +kernel) v7b52Ok v7b59Ok
def v7b61d := ne 0x9ac8a030c178744338201409018
def v7b61 := planBranch v7b61d v7b45 v7b60
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b61Ok : Consistent target raw 7 v7b61 := br7 (v:=v7b61d) (by decide +kernel) v7b45Ok v7b60Ok
def v7b62d := ne 0x137d37ae551c84e467e5d05c84e29867201426543112101013100000008000000002000010c40402010083c091e7a4a49291e14007
def v7b62 := planBranch v7b62d v7b30 v7b61
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b62Ok : Consistent target raw 7 v7b62 := br7 (v:=v7b62d) (by decide +kernel) v7b30Ok v7b61Ok
def j8 := hybridNode acts v7b62 db126 7
theorem chk8 {tab : MapTree PlanNode} (h : tab.all j8=true) : Consistent target raw 8 tab := hybridLevel (T:=target) (raw:=raw) (k:=7) (db:=db126) (acts:=acts) (prev:=v7b62) (tab:=tab) v7b62Ok db126Ok h
theorem br8 {v l r} (h : j8 v=true) (hl : Consistent target raw 8 l) (hr : Consistent target raw 8 r) : Consistent target raw 8 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=7) (db:=db126) (acts:=acts) (prev:=v7b62) v7b62Ok db126Ok h hl hr
def v8b0 := nd 12 0xf0bd5eb8f9bc81968249b2f5185000 10 0x1be9bf17796d1399389c29af226944dab9575801218001449449240e66a0a008900089949001a241b3a219a900a0480b93896d17713996c16c9779e4034034980162913092000000206c30000800000000000d002047c0044ca48005130f9d10cd080502409d77d19ca7116cc58a9c9cd1a51a93c1b3211b9b31aa21811088880000dc80000010000000001fd0004f340ab9410010189f37a29a138a8a0884c2ee242938a2d95f22d2ec153a28228aa927753282776552433211100019900000020000000003ba0009ec8157a838020312e6f43342915141109828c29c2a62732a729e29f3ca2400595883291049000000031180004000000000007500031c512ae5240008825cde8c684e282212e8ec8bc4e68b68d28d46a248012c49064a40a200000006230000008000000000fe80027920d5ca08009c04f9bd14d09c544425dbf89c4a98af9bf5760a9dbd9bd53131121101413b292190110000009089088811c80000010000000001d40004f244ab949c01a009737a21a148a0884ba2f938a2da2d22f228a281e51269059589a090000289449032980000040000000007740013c90aae514006b025cde8668522a2212ef34edeedc4e6e3e4e2692c12035b7186db24928a24924924903d98830020c912080249bf89200f4863c28220802e4e8ecc4e44e709e4e2ecae0a8ded493addd52a1a55531a4400000001e0d69209964890601200fc49206c43321e1411077 76 0x89bcc269b3cac254fb989bcc1438d96e311d9189302775560e2b3f248892fd25898068074bc8892f10cb6e849a06161892f0dd22d181c7c848892ebbaea599c95bc01892eb8b56f1071b21c888f1f3a1dd701639ef68836ea87049cf1ecaf6
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b0Ok : Consistent target raw 8 v8b0 := chk8 (tab:=v8b0) (by decide +kernel)
def v8b1 := nd 12 0xa4a8b68416a751c39131c2a7172000 10 0x77a7792717782737762ef3fab004620919449000004d30000000000000010d05004400e44ca4984012089d10ccc94805024061894db587c9cd8709c4bbcf3406004802c4d2008004b30000000001000000d0520c640824ca4984012089d10cc894805424061d7a280c406e8866442402a28120326d2e9c7a44e73965de4e27821249231a62691209240a260000000000080001a0041880000994920da06103a219a10900a048043a71b7139ba49389779b69eaa49291c6b8d9288108c000000001000000341401104001329261bc0820744333212014090183683d12733cb2712ef3c83d5494b1ae364a24902118000000000000040680102328012652401789840e88664424028120513bd1e092037a432f291d1514110999de8f04901bd2197148e8a8a0884caacab6938ab5939ab61b0050e009a00020383330004b92454220800712cf9e90cbca47450442614fcdf89cd4a09c4b64bbd465109dbc8d9d8c1438ca28a288174d414831f0001328200200c3e74433420151409018 76 0x89fb4611c99de1b88a189fb44f1aedb638311089d7f484382b84344e189d6ff9f03e4a0a544a89d6dc0129f7f3a727289d6dadb1090a31962a89c2b01ab7703492f0089c2af98ced0eed9fe889c196718fd4ec4c82889bddaecb531c42cc48
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b1Ok : Consistent target raw 8 v8b1 := chk8 (tab:=v8b1) (by decide +kernel)
def v8b2d := ne 0x2989389b6a94139a8c9a51451c4a4b1b89292591a0902000001e8d40083120001328241214c3e744334201514097
def v8b2 := planBranch v8b2d v8b0 v8b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b2Ok : Consistent target raw 8 v8b2 := br8 (v:=v8b2d) (by decide +kernel) v8b0Ok v8b1Ok
def v8b3 := nd 12 0xb749af7c765851a3e72590ea075000 10 0x3a53a42714984694723581b2492034826880fcdfa0209e483572a2002a00166f4538271511090183a53a427327227131657f4695774c38b08880a8021191901219080c880004000000000001fd0004f240ab9410014089b37a29b938a888480c2c2ac1a75938ac3139939234abba6a433a0002b2a0818888800908800000000011e80004000000000001540004f240ab9410495289b37a29b938a8884b93893918d98c15f98b1ab5b69c6900080c8c0200200000000002fa0219e481572a2000871366f4537271411090283db2717112bd6f570f36e4a492406dc4d2204136a0082792055ca8a00a00499bd10dca4504424060f6d2649c526114125cd237492481134406c6dd0104f242ab9554014400337a19c148a888480c1edaf4abf93895ea282f39ed6cea49202b1a491022980010000000000007740013c902af5050050024cde866e522a221203058658258057e4e257a6d92edb6c0d1003230000080800000000ee808679205562880021c499bd0cdca45044240a1d7a280c406e886644c402a2812032ebd14062037443322520151409019 76 0x8a1d9aaabc75dd4cd488a1d9946b378f82ea708a1d9946b3747eab6b98a1d9940b4d425d65b98a1d47232bfaa50de298a1d458dfe6e32826c88a1d4429f5714d643f08a1d4423f6cc7b0bf3989fc5ee7aa44fd8d58089fc5e94d7d17245b10
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b3Ok : Consistent target raw 8 v8b3 := chk8 (tab:=v8b3) (by decide +kernel)
def v8b4 := nd 12 0x9718fc7e56b85553bb2bd181000 9 0x18e138a082072059642600a26e269101c981000408000000007740032c922aa5440058e244de866e5822120403110524878837a432f2e291d14110993a44692713164982c51328900f188000128982ac5040040402cde8a704e2a2822120329d69304e28d28e458824984892490000f0ca80009e4c157282092260166f4538271514110983a446927227131657f35aa328900f1800100000000000048000128902ac5040040626cde8a6e4e2a282212032b424e6b08afe4e24e48d2aee8ece75c0d92414480008a60004000000000001540004f240ab9410490389b37a29b938a8a0884c1eda2813895e93bc8008900000128b02af5050040400cde8670522a2822120327b68a04e257a4bc80079000100000000000042000128902af5050040624cde866e522a28221203252663b3472ab2c533e4e27b59248d94412080e0c0000020000000003fa0209e481572a2002831366f453729141109008 76 0x8a5f38b54ff69c2871d8a4b25ce58ea99e94e88a1eb44de56bec0f7488a1eb44de567728c3918a1eb2e9dc6f06f14708a1eb2e9dc6a8d6e0b98a1e5f31276441450c88a1e5dcd1e675c26df08a1da40b455a576e859
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b4Ok : Consistent target raw 8 v8b4 := chk8 (tab:=v8b4) (by decide +kernel)
def v8b5d := ne 0xe94e909c89c4e64a78e60fa86c920c203482688114c0000200000000003a80219e481572a2002841266f463727141109018
def v8b5 := planBranch v8b5d v8b3 v8b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b5Ok : Consistent target raw 8 v8b5 := br8 (v:=v8b5d) (by decide +kernel) v8b3Ok v8b4Ok
def v8b6d := ne 0x3bd476475939c749779389e6b09221062692249208138c000000000000004340081100391329241004c2274433425201409008
def v8b6 := planBranch v8b6d v8b2 v8b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b6Ok : Consistent target raw 8 v8b6 := br8 (v:=v8b6d) (by decide +kernel) v8b2Ok v8b5Ok
def v8b7 := nd 12 0xe07c79aeb9b08296a855c3ea1f7000 10 0x1ff503e56a54cc749c4d446db6d24922090408460400000000000001140004f240ab9410490389937a29b960a088480413a3febfbb879389ed9d01f2a9292491b6db449022981000000000000007500013c902ae50412408244de886e582822120309be94e9b692e4e27b69547ab54a49246db6d12408a60000010000000001dd0004f242ab9450491200137a19c168a888480c26da4ba8a1389eda551b4da56db248d22480f8dba0009e58157382092070026f43382d1411090184df6584976552713db35512db92489b6da240025190000000000000007740013cb02ae5041240c004de8670582a2212030b3acb0bcecca4e27b66aa24052489b6d1200110c8808000000000003ba0009e48157282092071226f43372c15110901840e40b3db27140f2e328804cc0800204000000002120019448157282002071226f43372c1411090201995a95395f31d2712d2360945465104a204130200000000000000fe80021924544a8800b0c4c9bd14dcb044240402200160dff9ff657a57e5689c4c7654d524b423b2a0199999980000000088908888811c804000000000000011400043248a89510496389937a29b96088480393a4003ffbff3febfe1389edbfc3fbb87aea9687650111111100000000422432321021900800000000000003a800096491552a2092c41226f44372c1109017 76 0x8a60b23fc7760dca6868a605557ae165b69c568a6054445ef02a8710d8a60543e604af1034358a6053c28089e8de4f58a60525e778d03c021d8a60525878ecaaeb11d8a5f989c9e84788b03d8a5f989c9e7fff07c868a5f3bb485204ca7256
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b7Ok : Consistent target raw 8 v8b7 := chk8 (tab:=v8b7) (by decide +kernel)
def v8b8 := nd 12 0x9067bb62449f2e615f0ea075000 9 0xc109c8c00b4cbfc9c4b88b84b91361100001d8d50008808008c88000800040408f40000000800000000920004392055c248007124f9e924a474502409cdb49c58f89cd91d920df8f3592e92db13490040846a0a418f800099413090200b3a219c100a8a0480c29f938a94b16139b131bf313a2524fd26dac4d2248108c0008000000000003414811f0001328261204c367443372015140901863036d27363e27137e648647449e4716ce48db7a09050000e245a440f06a0a1089000099513094241b3a219c100a0480bb181b6939b161389bf313b13224f238b3913d048280007122d2206c30002000000000000d0520c7c0004ca0984a130d9d10cdc80542405cb689ccdf90009c4bbcff4fe69162c30c4c94407c60000100000000001a0a508f800899510014261b3a219b900a048100c26f4280c805bd0ce0b45450442406537a1406402de8670582a2822120329bd0a032016f43372c15141109019 76 0x8ac1b5c38f8a92ce2118aac67c5448b0b79d918aac66613b8e265bab98aab4e1c1cefc3336b98aab4cbe129817990b98aab4cb813f7bec3fb98a616de787e63949b0d8a616d65a97ff7a0ef58a616c01a0831282c1d
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b8Ok : Consistent target raw 8 v8b8 := chk8 (tab:=v8b8) (by decide +kernel)
def v8b9d := ne 0x1d1cad4a998ea079389ac692200078c0800000000000002400009448157282002031326f45372c14110901009
def v8b9 := planBranch v8b9d v8b7 v8b8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b9Ok : Consistent target raw 8 v8b9 := br8 (v:=v8b9d) (by decide +kernel) v8b7Ok v8b8Ok
def v8b10 := nd 12 0xca0b21aac8e479b619451304188000 10 0x7557572722712e62f2300220120100000100020817cc0000100000000002810010e48906072490049027a4927231e140100827274a3cd2e62712c04920b248289049209027188000000000000005020021c91a0c42093f81200f4924e3e3c2802010d0519750c5744337212014090100961836661161027251d2713ce51f4d83342334625332227746253322223423322211101102bd0810050e485060004920493a7a49271e15140173762722712e15f951d36d46d4506634924524409862480287242ab9410010049f3d24948e8a8a0480c2ad1392a9a8b2a9170938a8ea27c524b5309692d4c2d200008100003a989000a1c90aa01049241927cf492523a2a2812f1ad1b91a66ecea64e45c25cc4e29d022602226e0c2a2282620202224222222202220222057a0020021c90a0e0200078123cf492523c280200f1ac4e51b91a65d0ea65c24e289f0c03d440c2248248120c000010e48100010493cc91e7a49291e1400675b74572d7607597532722713ce2e6559873202362522243202201017d0010010e48100010493c491a7a49281e140163fb3f83f72e23ce2722712e645e02202c682200002000c20400410001ecc810010e48106012003c493a7a49271e1402017 76 0x8ae0875888cded5d7798acb36cb8c7124b1d4a8ac58b138a457c576728ac3229d00972d1c5918ac2cf6cb72573e90c88ac2cf6cb720fa65d118ac213be6986f71cd318ac213be69827d9997a8ac2094a293aa59709e8ac208f3d900c584a91
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b10Ok : Consistent target raw 8 v8b10 := chk8 (tab:=v8b10) (by decide +kernel)
def v8b11 := nd 12 0xbe7a618996e14ed37b306199000 9 0x27269869727151d6963763eae00124134900407862480287242ab9412490200d3d24968e8a8a0480c139347b47138a8e9bb3469e49d5c29229a44901e990000000000000004920021c902ae50492409274f492583a2a281203141ec1cc1b41d41aea64e47ea6ec4e2ab30cea602886c0a0086022402242220202220202051a0020221c9220e00092489234f492583c280200ed32c1cc1ad30d2e4e44e26ecd2ca3aab30cea44448c6a4400004406000864424442049a0920221c922a250492489274f4925a3a281202ed24c1cc1ad1ed1c4e44e26ecd1aa3aab30cea4448c6a4440000440600864424442047a10000000000000004920021c90aae50492489274f492583a2a1202e4e44e26ec85c5c45800830924928d144082600000020000000012480887248ab9410012249d3d24960e8a048100c3af45018815d10cdc94805024040268a89ce8a49c4bbcb2000c89a00104001e180000000000020006829420007226564c2109844e8866e4a4012020110ed0ea4e44e70264ea4e302054e98250752225555656542323221000001e11800008e48153283896041226f4e3227141109018 76 0x8b05de2317a76bedb0d8b05dda139412a44ef58b0521f2eba2ad78b5e8b04c479f00c23a74358b04c3fe104b1b824f58b04c3f811aac2ad3f58ae9f52429eb6a68ca18ae8db8100f55ba62a18ae24033af822360d08
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b11Ok : Consistent target raw 8 v8b11 := chk8 (tab:=v8b11) (by decide +kernel)
def v8b12d := ne 0x204c9c8ef49cc9d60409c4a9d16c34c364fe1d3525465a2400000001d4c000008e48153283896c41226f4e32271109017
def v8b12 := planBranch v8b12d v8b10 v8b11
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b12Ok : Consistent target raw 8 v8b12 := br8 (v:=v8b12d) (by decide +kernel) v8b10Ok v8b11Ok
def v8b13d := ne 0x38c37b37a38b33c2722713763882e25598722224635222002022030014132222110024d0490010e48151292003c493a7a492a1d1409017
def v8b13 := planBranch v8b13d v8b9 v8b12
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b13Ok : Consistent target raw 8 v8b13 := br8 (v:=v8b13d) (by decide +kernel) v8b9Ok v8b12Ok
def v8b14d := ne 0x4e24e04df4a72713db4aa4db4974d586576500111111100000000425432321022d1ba00096495552aa092e40026f43382d1109017
def v8b14 := planBranch v8b14d v8b6 v8b13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b14Ok : Consistent target raw 8 v8b14 := br8 (v:=v8b14d) (by decide +kernel) v8b6Ok v8b13Ok
def v8b15 := nd 12 0xd2dba8a2f8ce7125a946a31f18b000 10 0x4e290a52ebb64e44ea69634d100d9800001400000000040240328902ae5040040125cd8a468523a2a28221324e290a9004e451c8fa4ea7b6db56aa45192880f0c0000020000000003e92019e4a1572c20031800e6c5334291d15110982715e52975db48147e28e3db68d630902406060000010000000001f4900cf250ab961001802d736299a148e8a0884c14c94a93914794b96490080361a203030020000800000000fa480679285443080041a599b148d4a47450442609c5214a5d76d5709c8a395c89d53dddddca1d9511090c4448405b40000028000000000fa4806792055ca0800c024b9b148d0a47454442609c4b6a2309ccbbe200db24d2eb249a6b74d2498c361120003a1a8000204002265240028987ce8866a68402812eedef1e4eae2e4e259246246036c928a249204e35a480659284181092fc12401b148c878504410061839a61835a5c9c5474dd9a591f584949229a2406c62480887248a81412492249d3d2496960e8a0480c1bd1bd93948e97faab9389eed6024a2db65860844096600000000020000012400087248a8041001e649f3d2497148e8a04804396ba2b07306a8e9389731e6763000092011000108c0000004000000042490110e491502824924401a7a492d281d1409018 76 0x8c00e228df3eb176d988bffcbae13a9e78a4708bffcba81504ae067988bffc9a5ddd7af9f1098bffc885b648a2b43988bf014ac2056b0e9d918bb990cac39aa93c0c68b8e439a4de6ef8c4f58b4b4520589b60bf4518b4b2af18b7ee8adb8d
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b15Ok : Consistent target raw 8 v8b15 := chk8 (tab:=v8b15) (by decide +kernel)
def v8b16 := nd 12 0xabf9ce8a172b5fe4b933a1d315e000 10 0x6004e252a6144e660e6b036c22000005a60040001000000001660809f250a9861000824973d29148e8a08848141d513994e0e644010210000251a0558a0c00800039bd4cd09c54504424064ea89cca707220061000001000000000048000128d02ac5060040625cdea4684e2a282212032dfc52ebb733333054e4e27c6c6882090405a60000010000000001fd0004f250ab961c018189737a91a148a088480423b1d522f139a4ea2e1ab81224061a203037e80027928d5cb0c00c40039bd4cd09c54442406177cea8a9c9cca71275170fa50d92024908d101e1b500013cd42ae5860060025cdea6684e2822120308ce754b5c4e6538be2bb27cab24049211a203630000020000000000fe800279a055ca0c00c044b9bd48d09c544424060ab49ccb38b34a9ca70d4a91a4000405460041000000000001fd000c7150ab9610008389737a91a138a088481456e5080c61db148d0b4a0745044265b51b49b415c976cb248c00102480b4c000008400000000269201820b1502c24b34520a6c52342d281d11098 76 0x8cbaacd69e1044503e18cb270fa24cc9834ef08cb26dd1c76b535ee188cb15ef33056a3dc2018cb15756fbd689724f08cb15750fd314fee8188cb1542e9e75449c4188cb154289fd07243f618c893dadb398263b85d8c88240a8aa21778e5d
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b16Ok : Consistent target raw 8 v8b16 := chk8 (tab:=v8b16) (by decide +kernel)
def v8b17d := ne 0x90a4e252ebb64e44ea6b1a688060c00000200000000020120194481572820020000e6c5334291d151411099
def v8b17 := planBranch v8b17d v8b15 v8b16
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b17Ok : Consistent target raw 8 v8b17 := br8 (v:=v8b17d) (by decide +kernel) v8b15Ok v8b16Ok
def v8b18 := nd 12 0xcf6b499dc8546884f247d30118b000 10 0x138ac5ac6149a40ac41a49152505134d2203c300020000000000008a4806192055cb0800e01699b14cdca474442406162d599635631620a4d204fb6d86ae324924800004a492489036180010000000000004524030c902a018592708b4cd8a66e523a2212e4ea74e74c58a71c64869122521636880c0c08802000000000026920186481572e200385b226c52372a1d11090183252712952723242752933edb0b241184400000fcc08802020000000026920186481510e2001849266c5237291d11090283868ec8f35448f22738ef2f136c271559850517602153433301021017d000100000000000034008102000132a200354c3e7443393420140900877963053f27163227364b2ef47bbcc50e40ca248004130000000200000000d05084080004ca8984a10059d10ce0cc80502406277c3c1240af4a4523a2a282212032aa64e2ac8ab860e4e6aba7caabac4db408019980000100000000005982027c902a0104b240925cf4a4523a2a28221307164e64e272271e71c6147ce3658b134405a6004000000000000166c009f250aa961001825953d29150e8a088480c2a99c8939938983ab22ae2aea3e24862c69b6880d8c0000080000000002cd8053e481572820030092e7a52291d151109018 76 0x8ced3d79726f7af5fc08ced3d79726b0172c098ced3aa76e1ec83182d8ced3a51150e9d4b7098cdecb7c6c4d1f013118cde7cc0af8f05cd4118cbbc67fc5ab256b2988cbbc67fc5a6abe7ee18cbaad2cf7206f365058cbaacdc9cb516a8898
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b18Ok : Consistent target raw 8 v8b18 := chk8 (tab:=v8b18) (by decide +kernel)
def v8b19 := nd 12 0xa819037726244b13691f7075000 9 0x12b92b5204b149d52b0d6daac4db69808101e1bd24033c902a0105b241800cd8a670523a2822130b2c4e27529004e44ea526b188f8d8d1240426000400000000000120900ca240ab9410010000336299b948e8a888480cac5938ac624016293aac41f6d96cac49b4d8081004830002000000000000fa4806792054020b64830019b14cdca47454442609c4ea5204a4d630b1a248054c0008000000000002012019448157282002005a66c5337291d14110901958b27158c4812c558835a6d8ca48a40801b180010000000000007d24033c902a010592408b4cd8a66e523a282213074e75271c4ea74c58d10079811004000000000048240328902ae5040040b644d8a46e543a282212032b2c4e2752ab84e44ea5267d408d1000426040404000000000120800ca240ab9410010049336291b948e8a888480cacb138aae162ad113a9adb524925136da251022981010100000000007d24033c902a0105b240924cd8a46e523a2a22130eb154061436c5237291d141109029 76 0x8cee5880a45df5538e18cee57229a0ac33c6988cee57229a0649b92e18cee571c9b6589b89c08cee571c9b6110356098cee544a9714d6f422d8cee53fa3ca97e665c08cee53fa3ca504e32098cee53f43e04ac0e109
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b19Ok : Consistent target raw 8 v8b19 := chk8 (tab:=v8b19) (by decide +kernel)
def v8b20d := ne 0x13893913aa57256962a40a5622491724a382163688108c6920186481572e2003880066c5338291d1109018
def v8b20 := planBranch v8b20d v8b18 v8b19
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b20Ok : Consistent target raw 8 v8b20 := br8 (v:=v8b20d) (by decide +kernel) v8b18Ok v8b19Ok
def v8b21d := ne 0xaccaa64e2ac860e4e6abaab88d7c6dbb9d8d80000002492594481b0c0000080000000002cc0013e481500825930c92e7a52291d1511097
def v8b21 := planBranch v8b21d v8b17 v8b20
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b21Ok : Consistent target raw 8 v8b21 := br8 (v:=v8b21d) (by decide +kernel) v8b17Ok v8b20Ok
def v8b22 := nd 12 0x9367bd6595e44302c52501db166000 10 0x4e2d30d4c4e6aba722d4e7ba926492248a691204230000020000000000b36014f92055ca0924810029e948b4745444240609c5a61a989cd574e45a9cf753244534890181800001000000000059b0027c902aa50492409654f4a45a3a282212030d1ed46aba4e6722580001b6920880199910001000000000059b2027c902ae50492409254f4a4583a2a22120313be1e092077a522c1d1411090201960e6982732716a73916a655d477d9248924940001214c4d348819cc00000800000000024d0113e4915028249344b2a7a522d1d110901727327143839143730a3421524946d10171811000080000000049a0227c962a658400689254f4a4583a2212040315b142031496c5338291d151411099ad8a1018a4b6299b948e8a8a0884cd6c5080c525b148dca4745450442652c49c4ea52009c89d52b4fac688054c0000020000000002412019448157282002080066c5338291d151109019 76 0x8cfdbb92fd370ead2dd8cfdbb8cfe91d5296058cfdbb111ed0cd046c58cfdbb0b2030742f5c58cfca1e9d59bc666c058cfca167f73a656cbc58cef7229cbf93d99fb98cef70c5c2fc587bce18cef6d9d659b13a5c098cee5886a307a85a970
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b22Ok : Consistent target raw 8 v8b22 := chk8 (tab:=v8b22) (by decide +kernel)
def v8b23 := nd 12 0x8b78427cd6734d936f200075000 9 0x4d42501880b6299c160e8a088480ca6a1280c405b14cdcb0745444240653509406202d8a66e583a282212032a284e2a244e49584ea7467db6d85924823492411000a26f4900cf240ab9412490200136299c168e888480c35c138b5a93925613a9d19f6db61649208d2490440028990000000000000007d24033c902ae50492408004d8a670583a2212030d7c4e2d6ab1074659240d24812480007264404000000000001f4900cf240ab941249022d136299b960e888480c223138a1b93919213a9d19f58d1000078c0880204000000002410019448157282002049226c52372c1d11090201989a56627138f8a030730a27347d62495b1365101b180100000000000005980027c942a01840020965cf4a454523a28221309a84a031417a522d1d15141109019 76 0x8d3166b5267e2532ac58d3165571c2679984c58d3165511d8140147ed8d304d93dbee5818cdd8d304d11fd8816700c58d304badf48b3151ded8d304885972ecd2a8ed8d011e18d2db0b3c3e18cfed536262d1d6fcdd
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b23Ok : Consistent target raw 8 v8b23 := chk8 (tab:=v8b23) (by decide +kernel)
def v8b24d := ne 0x9a84a031417a522c1d15141109019
def v8b24 := planBranch v8b24d v8b22 v8b23
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b24Ok : Consistent target raw 8 v8b24 := br8 (v:=v8b24d) (by decide +kernel) v8b22Ok v8b23Ok
def v8b25 := nd 12 0xc99b0e9cc8506984d635d206075000 10 0xc1cd28da0aba4e6f186b6001a0110139800001080000000049a0227c962a058492688414f4a45a503a2212030a7cc32c68a744e280aa707ada595692724691204230000020000000000d052046c0025ca0904813099d148c88054502406239ce0a3da404bc89c4d508c14094d1041088114d414811f020172c200300c2e7452342014090100853c7918e79017862f22718f645a7c39984d30b0000000922922881bcd4008102020172c241304c2e74523420140900773879279127377478627140577f7825559837416335333334000000000321133121024d14140112020172c24130482674523320140901753b61953753a27140553863446d23f247948dba0000001a3236d2207530000020000000000d0500c6c0025ca0904c12099d148c880542405cff1014bcc9c501900cd5a69065188b29101e18010000000000000682902360432e5840060984ce8a4644028120403116e58a4e274d1404ea6b1a201230220080000000000b04806712054020800016c99b148dca8a47450442655996362dce9a280b14c909d516fd644924db45101e181100400000000004d24030c902a01c40030b64cd8a46e54523a221309a84a031016c53382d1d151109019 76 0x8d430861710e8b6d35d8d405c6c81c4519ff618d3f67874d81e7942818d3f67874d7d6e10eca8d3f43e97390c112cf28d3f42c958ce42dd5618d3f42c35a2dea084618d34c53672cf72fa1098d33ab9349d964377098d31673d0389a05f3b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b25Ok : Consistent target raw 8 v8b25 := chk8 (tab:=v8b25) (by decide +kernel)
def v8b26 := nd 11 0x694a532d185a962be3a83a800 9 0x19853ac9c8e917b09c52757ad137c400492403400000148e30881a4c0008000000000002a80008e481572c2893841266f53372711090172723a44162712ce412341a1c69b0d1017181100400000000005700431c902ae5c40070e24cdea46e4e2212040309a84a031017a522d2c1d141109019a9c60e698a9f6a655d2733916a74c3b188aa199989908809080400040000000001268089f248a8141249225953d2916960e888480c3af85018815d148c894805024040265a09d49c89c49c20144540000000000000120900c2240a8041481c249336291b97148e8884804a6a1280c305b148dcb4a0744424065d7c280c40ae8a46442402812020133be1e092057a522e291d141109009 76 0x8d9ec9225a97a35ac898d9ec5f9fd3b3f337898d873aad5c6ca10e6c58d86210a3376924bcc58d7deb2f702195ad1498d76c9adde1f6b3c9498d76af7f1102f32b0858d59811ed07ba79bb1a8d443c3367211241621
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b26Ok : Consistent target raw 8 v8b26 := chk8 (tab:=v8b26) (by decide +kernel)
def v8b27d := ne 0x9a84a031017a522d281d141109019
def v8b27 := planBranch v8b27d v8b25 v8b26
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b27Ok : Consistent target raw 8 v8b27 := br8 (v:=v8b27d) (by decide +kernel) v8b25Ok v8b26Ok
def v8b28d := ne 0x9a84a031016c53382c1d151109019
def v8b28 := planBranch v8b28d v8b24 v8b27
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b28Ok : Consistent target raw 8 v8b28 := br8 (v:=v8b28d) (by decide +kernel) v8b24Ok v8b27Ok
def v8b29d := ne 0x2571389d4a4093913a949a56a3eb1a248078c412019448157282002000066c5338291d141109019
def v8b29 := planBranch v8b29d v8b21 v8b28
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b29Ok : Consistent target raw 8 v8b29 := br8 (v:=v8b29d) (by decide +kernel) v8b21Ok v8b28Ok
def v8b30d := ne 0x89f2e127289a87f2712e62e247c934a2493893626512480490490881dcc480010e48150092001c493e7a492a291d14097
def v8b30 := planBranch v8b30d v8b14 v8b29
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b30Ok : Consistent target raw 8 v8b30 := br8 (v:=v8b30d) (by decide +kernel) v8b14Ok v8b29Ok
def v8b31 := nd 12 0xcddba0a248e87455ab43e2b0164000 10 0x137c1406402dea46e4e2a2822120327533325264e24e54004080800000000000002400009448157282802031266f523729141109010094eb49d49b2713a44e53555a5249236d92880fcc0000020000000003fa0009e483572820920c0066f5338271511090184eb49d49b2713a44e53555a5249236d92880fcdfa0009e4c157282892040066f5338271411090184eb27327249d5eb2713a45ec475e48f69239646db251027180010000000000007f40013c902ae5051240800cdea66e4e2a2212030b42cc04e493abd64e2748bd88eb34a48e591b6c94408a60004000000000001d40004f240ab9414490209337a99b938a088480c275af8b389389d216400225b6da480203c30000020000000000fe8002793055ca0a24818019bd48e09c5444240616116849cd7c49c99989c4e911f00059228d20080e4c0808080000000003fa0009e48157282892071266f5237271511090182ce2723a42714142e348804cc0880200000000002400019448156282002071266f523727141109020199999b44142932712c8c93190412880ccc08000000000000023802086481572e2803831266f523729110901008 76 0x8da0f9464dc7b58dc898d9fea67b6b77f8e4298d9fe42f8b2fd0bf6398d9fe4298c8a973b9618d9fe2cb8232eba13618d9fe2c5838db21d6898d9fe1072dce8be95618d9fdfa324d1a6cb2898d9fdf9d26314df61898d9ed0c48dc170cba29
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b31Ok : Consistent target raw 8 v8b31 := chk8 (tab:=v8b31) (by decide +kernel)
def v8b32 := nd 12 0x96f7e766e4b64412d715f0ea075000 10 0x254c548462b6291c9a138e8a8884cba71b4c84939c841779389e0841d4c4d12490407e60000000000080001a0040890000994920da86143a219e9a100a0480451b3c351ba011c11389ac1446d9281041003c30200000000000000d052047c0005ca0904813099d148dc805024040218c28d9e45e1900a8dce089c516fa0b0c4924902cb051241049206b30200000000000000904284280805cb8904e13099d148dc80240401d37c1406406dea46e5828221202012ffb4c73687464e258db6924492082407260400000000000001fd0004f240ab9410490389137a91b9608848080431831f29fa94938d17939d171bf3242a4c238b22aaa11910880968a0a1081000099513094261b3a219c1b900a0480c26a1280c305b148dcb4b074442406537c1406402dea6704e2a2822120329be0a032016f53372715141109019 76 0x8f21c7f40478ad0b6788ee8576419e82bcb2a28e2df2fbd3de49c30f28e2cd958aae83b006f28de2f89c38d335ea2568de1def90fdd27278568dcd2bd30fdc8d7a6b98db9c827d36afa099ed8da0fdd2b425df820398da0fc6eab28fa63d61
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b32Ok : Consistent target raw 8 v8b32 := chk8 (tab:=v8b32) (by decide +kernel)
def v8b33d := ne 0x9be0a032016f52382715141109019
def v8b33 := planBranch v8b33d v8b31 v8b32
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b33Ok : Consistent target raw 8 v8b33 := br8 (v:=v8b33d) (by decide +kernel) v8b31Ok v8b32Ok
def v8b34 := nd 12 0x9ad81669d6285b342e3172a214b000 10 0x1ca9cf49c9cf09c4b98f89ced1244925f56020e24d10241808000000000000041200218800a252410781274f49492503a281203085084e8484e469e5c84e27c48f9b02c2db0cb440004230080000000000000820004310015ca48007124f9e929249c7450240a0e78e649c49ca2ba2b0d5c0e06c924144001e180000400000000004500433c902ae5440010e26cde8c8a6e4e28221315b142031076c523837291d1411099680ac428e1b6291c1b948e888480cca92c6ca82b14a74a694b9f6d9db000db6c2203c302000200000000009a4806092054028964a1a199b148e0dca474442616b0b296e49cd6e09c8d63440246a0940c0140ab1418118200736299d1a138e8a0884cd67835c271db14ce4d09c7450442649ccb296649d56609c8d634402460000442000000001a0900c0140ab1418108a00736291d1a138e8a8884cad62d5acc939939161688048c00008000000000034100180281562820010686e6c523a34271d1411099 76 0x9de6067b7a94fe5949c9de606252a56a4c3ad89bb759eb96fcc1865b99010330f39e97ac4809900f196c10f7e5851c0900f196c10f36c01e098f21cc7a795e27046508f21cb166334b85da788f21c9581aa21bb22508f21c9521bfce22e578
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b34Ok : Consistent target raw 8 v8b34 := chk8 (tab:=v8b34) (by decide +kernel)
def v8b35 := nd 12 0x8527135b345c30b2962211ac000 9 0x26f8280c805bd4d10dc9c5044240652749c9979c449afef28034400040000000000011401047240ab971449c200337a9a21b93888480c1dea4f13893993913a9ac6a344036600000200000000010000048240ab1410010200f37aaa299138a8a0884cad7ad713893993913a9ac688048c00000900000000020000090481562820020713e6f544532271514110993bd5c42712732725a02755c247ffa1f58904c2040786140004f250ab9610006389f37aaa299138a0884c02d87c6881de92924b07450240402417c3c9440ef496924e3a28120201201e1e4a2057a4a49271d15140901972a9f82729f73e29f62e42714491206afa88882c944104815cc0400000000000002010010c40406010083c091a7a4a49271e1401008 76 0x9f3943890c454c8dfe19f3829e5e34f3dcb5e19e4c6eee25f7c6215809e4c6bc5be82d9927a89e4b5544fe5c7ddaea89e291f243cfd063af5c9df2b69d5159be8a80f9de71fce51f185de98f9de66420045309125f8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b35Ok : Consistent target raw 8 v8b35 := chk8 (tab:=v8b35) (by decide +kernel)
def v8b36d := ne 0x139138ee552564e467ee765fe5c84e2a9783111765433130112101017100000008000000002080010c40453292083c093e7a4a49291d1409008
def v8b36 := planBranch v8b36d v8b34 v8b35
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b36Ok : Consistent target raw 8 v8b36 := br8 (v:=v8b36d) (by decide +kernel) v8b34Ok v8b35Ok
def v8b37d := ne 0x15b30cd09076c523934281d1411099
def v8b37 := planBranch v8b37d v8b33 v8b36
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b37Ok : Consistent target raw 8 v8b37 := br8 (v:=v8b37d) (by decide +kernel) v8b33Ok v8b36Ok
def v8b38 := nd 11 0x3afeeaceb802353f54dc3a83a800 10 0x980b24bc62b7a9a91a138a088480ca6a1280c40de96d24b0745024040253509406202f4b8924e3a2a28120329a84a031017a5b49271d151409019a19a1375527272a7cb2713cb24926950a3402441004d30000000400000000804004300541810124c12469e96d249c785004021c07b12a18af4b692523a28120201324efa04e5244e551a84e27964ac453491410203e30000000400000000820004300354030924c124f9e96d24a4745024021f49f39f2dca9f109c89c4fbcdb8e86dc61a203b300000004000000008240043006544b0924c124e9e96d24a0745024061c07b22a18af4b6924e3a281204032e0158950816c535234291d1411099 76 0xa1cd5b5910a5c3dc618a1bf1fac0ec62aef775a17d23a7503aaaa9280a17d205623baaa931a8a17c64a7d61c2dc6e11a17c11778caa7493948a17c11778ca5fb10591a17c07034c5e230dcb5a17c06acfc2442fb6a8a11bcfb0287921f4598
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b38Ok : Consistent target raw 8 v8b38 := chk8 (tab:=v8b38) (by decide +kernel)
def v8b39 := nd 11 0x7f8f0779a21bce44a6c03a800 9 0x4bc45e3b62712734a64b63db6da46b1a2490000fcc0000000040000003800009e48357296096e0120706f4532271511098700ac3a840b7aaaa2299138a0884cc961bd49593939d97fc4d938a3ffc93ac0db2c1288204830000000010000000820004310015024820f224f9e98924a47450240227ddd568789ca8768709c4fb6492cac6002d0049288200b46000000000000000500800870020300824ce24883d2fa4938f0a0080426f8280c805bd4d48dc9c5044240656859829989c97ae990e917b09c5304ec6ccc6ca686442024201010000000000004500011c902ae5851260e24cdea6a46e4e22120309a84a031017a53522c1d141109019aa6aa5aa439126a12800b111000000000000004122027c942a658492609b54f4a6a4583a2212030e0158950c37a5352291d141109019 76 0xfe4b0e47cf74094c0e1b367be595a2a0965ca8aee0946980ad93265d4a58caa087913e2b909aa2bbe6cd9702260b489a2bacd2a6e0c1748a89a219c23b91014c448c5a218a898680b3d81ec5a1d6b4070ee595e8a98
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b39Ok : Consistent target raw 8 v8b39 := chk8 (tab:=v8b39) (by decide +kernel)
def v8b40d := ne 0x49bab3138c9b49a9839ac803088078c081013e4a1500c249304dae7a5352291d1411098
def v8b40 := planBranch v8b40d v8b38 v8b39
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b40Ok : Consistent target raw 8 v8b40 := br8 (v:=v8b40d) (by decide +kernel) v8b38Ok v8b39Ok
def v8b41 := nd 12 0xa539047cb6a062b4f648131b175000 10 0xfe64e22a00a204000000000000210980048208aa11104b618903837a19b960884808049cecea1393fa1389703440058c00000000400000020002094401572a209683120706f4537271411090097f47f2272271261201840000000000000021008104a200ab951c4b400903837a21b938a088480ca542689388e04028800000000000000420102094407572ab89680000706f43382715110901968c2cb2861b837a19b938a888480c9eb9391ed1389390082000008000200000084c082510055ca8801a1c481c1bd0cdc9c5044240a497a140639ae6de8a644e2a28221328bc50cbaa4e24e64e44ea7d634402a60000000000800801000004a040ab841048038913937a299138a8a0884c9de9539389399392cf13aae5236d92036df5892098081028980000000002000007000613c902ae52412048244e4de8a644e2a2213097854e76c4e24e64e44ea7b74bac688090c000000004000000200000944815728209603120706f453227151411099 76 0xff7b5deee5a68683dd6ff39be7a4a841031c72ff39619231245dd1242ff395ffd0397eb45ae1ff395e98fa9b0627809ff395e92fbf633cf352fea727f12495361fb80fea7141c513a52d8110fea5fa7928444415710fe4c27eaf86a180eae1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b41Ok : Consistent target raw 8 v8b41 := chk8 (tab:=v8b41) (by decide +kernel)
def v8b42 := nd 12 0xb419f68bf7746294ec3831af000 9 0x30130093a9389f01785928800e9800100000000000040280430001205048040186ceae88664402a28120332c52c24e4fe84e2581a201230200000000000400800006102055c2082401c489c9bd14dc9c5044240252a09c53bd2609d201440000010000800001001004a043ab8450481600339b7a19c138a888480cb29a779392bf938960688048c000800000100000212220940815708289005126736f4337271511090197f427180b2723992c6d10091810000000000020040000328102ae10512008244e4de886e4e2822120329d6cd09304e24fc240408000000000100000202000941c15708289004002726f4338271511090196533da59f66827257f2713eb034403060404000000800001090104a040ab841448028913937a19b938a888480cb9ac8c9a44e0cdf93a97896e938a6aaaaa9008143803222aa188908080e680000010000000001a08410980008149201a061f3aba219a100a0480439ab9a13ab989389779f039222492449a6be6d8120b12688168c0008000000000003414001200010292403c083675744333201409018 76 0xff94da9ecc19057e63bff94aaaba3544afb2a1ff9460032fc30956b80ff945e9f26c624388a8ff944dc389f4989a871ff944c2e5c68260f110ff944aca536b40f0e38ff93e5b997d221ef5a4ff93c21bbde574f13cc
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b42Ok : Consistent target raw 8 v8b42 := chk8 (tab:=v8b42) (by decide +kernel)
def v8b43d := ne 0xfb4facfa49d4bdcb749c4f811b6cd92f926ed63440114c0000002000000003410801b00190092001c4c3675744332201409028
def v8b43 := planBranch v8b43d v8b41 v8b42
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b43Ok : Consistent target raw 8 v8b43 := br8 (v:=v8b43d) (by decide +kernel) v8b41Ok v8b42Ok
def v8b44d := ne 0x3b72a73bd27127327239a2753b04e66666208765422202300201018d00000000000080003800009e48957292006c4120706f4632271411098
def v8b44 := planBranch v8b44d v8b40 v8b43
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b44Ok : Consistent target raw 8 v8b44 := br8 (v:=v8b44d) (by decide +kernel) v8b40Ok v8b43Ok
def v8b45d := ne 0x8292c04e44e24c9003082000010000000002000009448156282002871366f54453727141109009
def v8b45 := planBranch v8b45d v8b37 v8b44
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b45Ok : Consistent target raw 8 v8b45 := br8 (v:=v8b45d) (by decide +kernel) v8b37Ok v8b44Ok
def v8b46 := nd 11 0x3bf5eaaeb40245c1674282c3a800 10 0x2fb2b81389ac9391399a551a2018300000080000000008044108120552a09008024f9ede90ca474545044264d689c4d60d589c8d64d309cd16da92fb296c64a203f30000800000000000b140008822554e4800712ce9ede90ca8745044261a0a32ea18aeae8866e402812020120a8682790777754332201409010094d5e501880bc3a2199100a8a0480ca6af280c405ddd10cc880545024064150d04f20eeee8866840281202012ef51ff2084eae6b2044e27964b04854025124d20409a68000000000000001a004189008081412092261f3bba219a100a04804139bc53ca13ab9abbd1389e452486a800944934880269a0000000000000006808422402020504c248906ceee886664028120300a868279077774433220140902019 77 0x201112f0af96e1caa96f00877e32ae2c5820724804138970f197ed0be63ffc682219d7e736b021ffe0ceeb99d9d906100fff054f8063d92da4687ff7b00968fd94673c43ffbd804b47dabd2cf45ffde78e9f014049a3f2ffef3b4edea72b42968
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b46Ok : Consistent target raw 8 v8b46 := chk8 (tab:=v8b46) (by decide +kernel)
def v8b47 := nd 11 0x20eba8666af9249d42be3a83a800 10 0x2b628406292fef486523a2a28221335b142031497e7a43291d1514110996828c1a861bf3d21950e8a088480c810ca34a51df9e90ca4745044240a53591406206eee8866e4028120201310524378c57b7a432d1d141109019254c538483bdbd21960e8a888480cc414959e315ede90cb0745044240a660a486f18af8f486523a28221201330524378c57c7a43281d141109019 77 0x201ca7f61dc647144c0100e52fea300a0b8432880720b4bb0c1e7694a640390590421ce8fb20a201bbd70eb0af15fabf300ca8c92b5a23796bdb8065460b6af097b8e4dc032a30435cf17465f920192c2681d7b7dd666f00c956bfce75e6e8a5b
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b47Ok : Consistent target raw 8 v8b47 := chk8 (tab:=v8b47) (by decide +kernel)
def v8b48d := ne 0x130524378c57c7a43271d141109029
def v8b48 := planBranch v8b48d v8b46 v8b47
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b48Ok : Consistent target raw 8 v8b48 := br8 (v:=v8b48d) (by decide +kernel) v8b46Ok v8b47Ok
def v8b49 := nd 11 0x288c9c666af9249d42be3a83a800 10 0x25e15393893993913a9db1f58d100a9800000000000000840200128802ae48712e00240e0dea6644e282212032e2059650c3706f5232271511090193b72a72712732722753b63eb1a2003060040000004000001008004a240ab961007838903837a919138a0884814b4146214205f9e90ca8a47450442653509406202fef4865a3a2822120329a84a031017f7a432c1d1511090194d42501880bf3d21968e8a088480ca6a1280c405f9e90cb074544424065a0a310a186fcf686523a282212012d0518350c37e7b43281d141109019 77 0x2039aaf8d3f1a797c16301cd54a440d1316bcb180e6aa4f21162f89bfd404aa1e0cf4f9ab620a2024e697c4e3ac3c7a4901273442475c59bede48093927bb47a9a62d264049c91ee24d0b282c3201cc49efaa95c2f0c9100e61a8395030975d6c
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b49Ok : Consistent target raw 8 v8b49 := chk8 (tab:=v8b49) (by decide +kernel)
def v8b50 := nd 12 0xaa89718146ae5644232aa171000 9 0x12fd7549c49cc9c89d5278fac688054c00000000100000020000094081570838900412e736f5332271411090194fd2722755ae27c8051000001000020000040040128102ae1071200e25ce6dea4644e2a221203277a4e24e64e44ea93c6b6c688060c000000001100000200040940815708389004002726f5332271511090193bc5d527127327227549e3eb1a201530000000004000400800002502055c20e24010489c9bd4cc89c504424064eb13f49c89d56b8bc688044c000008000100000200040940815708389007122726f5232271511090193bd4ee4f745e27352a0003840000000008000001000184f251ab96b0488e09739b7a99913888480c1de93933493ab3f9539ab64b65c2ca200003c300000000040000008000c2792855cb4e24410489c9bd4cc89c44240615c09c49c89cc9dc8061100000000000000050020810902a1104a041127d04f486523a2a28221324e914c6b44e31484e51446984e69882722265554343112101410c50002a08952892001c4b3e827a432a1d1411098 77 0x1022857cccbb85acf15081142a55367e27be6a8408a10ff7dc0ac42cee2045087eff0baef0edc1022840d599a16c352e081139f14d16126063a84089ca9533d9da31338204081074712ff11aaa70202eee76a0d42587c0
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b50Ok : Consistent target raw 8 v8b50 := chk8 (tab:=v8b50) (by decide +kernel)
def v8b51d := ne 0x4bc45e2712733b62c68803cc00000000000000424100094483572c789f00000706f533227151109019
def v8b51 := planBranch v8b51d v8b49 v8b50
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b51Ok : Consistent target raw 8 v8b51 := br8 (v:=v8b51d) (by decide +kernel) v8b49Ok v8b50Ok
def v8b52d := ne 0xd0519650c37e7b43271d141109029
def v8b52 := planBranch v8b52d v8b48 v8b51
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b52Ok : Consistent target raw 8 v8b52 := br8 (v:=v8b52d) (by decide +kernel) v8b48Ok v8b51Ok
def v8b53 := nd 11 0x387e9aa572d9b6af82be3a83a800 10 0x76e55a4e64e285258c94402a600410000000000010088030040ab161000824973dbd29138e8a0884814a6af280c40dddd148c880502404025ce2925cd690c9c4b48d20924100910407c60000000800000001000118d81848161209a26133bba291910048080402662a5e41dd5d148c8805024040269b89c9051fd09c4b8d10081810000000020000040000328102ae1051200e244e4dea46e4e22120201284e250298b706f5237271109010093869192759182f19132713edb6105a801b6e3251040a064000000000000001a08400100009149201a861f413a219a100a0480434146594315f9ed249c74502404025a0a310a18704fc86523a28221201310524878c5827a432e1d141109009 77 0x2081432ab090200490a10371e1929e8db641aa181b863f7bacbd3bf850c0c599ce591a4a3971d2062baec9d776c8b08e302baeb3392eb298ee428143d4a0e0375d5b29e409bf2577d8a80b81b2204c32b5922579760dc902460d01fe53495da00
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b53Ok : Consistent target raw 8 v8b53 := chk8 (tab:=v8b53) (by decide +kernel)
def v8b54 := nd 12 0x89272059b5264b13481ae139000 9 0x34186214615f9e948a474442404025f924fc9cdd0c9c64e8d5b0a0924134480d4c00000000000020020000d22481500e25938492e7e7a52291d11090087e67e57457e27de7dd27327147b756e489a20060600000000000010010000c91240aa971249c25953f3d29140e888480c34186594615f9e9489c74442408064e9c31a5316f6f4a4583a22120201276c97854e4e24e64e44ea7bac688060c000000004000000200000944815728209623130846f4532271514110993b72a72712732728b52758c146180c87c2c482610204530000000000020000ea0002792255ca4801b104c211bd18c89c5044261c02b12a186f6f4a4523a282212012e84d9a4e64e24e04030800000000200000024180000481542c240300b2a7b7a52281d141109019 77 0x10465a2e19f6899ac3188232d170cfb210147b0c119661b57c712099a1608cb302e1dc4d0280f1044c18b16e3152d92d4821cf97be364aedf888c10e371377cff32180aa081448402a0e63795e1040a19abd4bf59ba214
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b54Ok : Consistent target raw 8 v8b54 := chk8 (tab:=v8b54) (by decide +kernel)
def v8b55d := ne 0x4a98a909077b7a52271d151109019
def v8b55 := planBranch v8b55d v8b53 v8b54
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b55Ok : Consistent target raw 8 v8b55 := br8 (v:=v8b55d) (by decide +kernel) v8b53Ok v8b54Ok
def v8b56 := nd 11 0x300c6a7eae01249d42be3a83a800 10 0x77a91090d27590c90a2713c920c26a004a2689241027180000000000000806c01002000022524826a984910e88668402812010ef4f7cf784eaf766da4e279242498750004a2681004e30000000000000100d810004000044a4984f1209221d10ccc805024061c0a304a18b10e8866440281204032e0158950c3827a52291d1411090099652727f42712720051000000000800000040004128802ae54412d0626108de8a6e4e2822120129a84a031037e7a522c1d1109010096830cb28c2bf3da9138e888480804a6a1280c405fde9489c74544424066b628406292fcf4a4523a2822120129a84a031017e7a52281d141109019 77 0x212df3511ee5dd42dd4d096f76eb1d423d18cce84b7bae281efb30721ec1616535343a06fd2e320a4f130e31c6abc454504a8b116218450081458233d366eddcd2cff4c4119b061bd283f32794208cd790990b45dd72c30466b210881256e9085
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b56Ok : Consistent target raw 8 v8b56 := chk8 (tab:=v8b56) (by decide +kernel)
def v8b57 := nd 11 0x54b828e7d952b548072cab000 9 0x4d42501860bf3d29a9138e888480caea9de13913a92e4028800000000110000020000094081570c389104122726f535232271109019481e699461c43a2919100a0480804b41465d431621d10cdc80502404024e0a1a2518710ee866440281202012b0519150c588744332251409010097028c12862c43aa199100a0480804b814609431625d10cc88050240402594152193c9d49c4b4610008074c000000000000040240002180009108261204c248874433220151409019 77 0x119819f477fb340293788ba1972e716dee59570433c870230f17c4355da14bc4bfafb1f8b9219d09cd5557c6bc650250a84c9f2eae5b85deee66425c76bfa325f5e99b7612e399aef6b404eec3b09708f6e2b75cda5f3d
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b57Ok : Consistent target raw 8 v8b57 := chk8 (tab:=v8b57) (by decide +kernel)
def v8b58d := ne 0xe0518250c58874433420140901009
def v8b58 := planBranch v8b58d v8b56 v8b57
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b58Ok : Consistent target raw 8 v8b58 := br8 (v:=v8b58d) (by decide +kernel) v8b56Ok v8b57Ok
def v8b59d := ne 0x9a84a031017e7a52271d151109019
def v8b59 := planBranch v8b59d v8b55 v8b58
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b59Ok : Consistent target raw 8 v8b59 := br8 (v:=v8b59d) (by decide +kernel) v8b55Ok v8b58Ok
def v8b60d := ne 0x1de938939a4f13e4028800000000110000020020094083570860901c00e736f533227151109019
def v8b60 := planBranch v8b60d v8b52 v8b59
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b60Ok : Consistent target raw 8 v8b60 := br8 (v:=v8b60d) (by decide +kernel) v8b52Ok v8b59Ok
def v8b61d := ne 0x103dfcc9c47840248080000000000000212031940815708209007122726f43372c110901009
def v8b61 := planBranch v8b61d v8b45 v8b60
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b61Ok : Consistent target raw 8 v8b61 := br8 (v:=v8b61d) (by decide +kernel) v8b45Ok v8b60Ok
def v8b62d := ne 0x2712759d2272938a4ea4d9e5d480012490400000148e3088198cf80208e483572e20938c0066f5338271109017
def v8b62 := planBranch v8b62d v8b30 v8b61
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b62Ok : Consistent target raw 8 v8b62 := br8 (v:=v8b62d) (by decide +kernel) v8b30Ok v8b61Ok
def j9 := hybridNode acts v8b62 db126 8
theorem chk9 {tab : MapTree PlanNode} (h : tab.all j9=true) : Consistent target raw 9 tab := hybridLevel (T:=target) (raw:=raw) (k:=8) (db:=db126) (acts:=acts) (prev:=v8b62) (tab:=tab) v8b62Ok db126Ok h
theorem br9 {v l r} (h : j9 v=true) (hl : Consistent target raw 9 l) (hr : Consistent target raw 9 r) : Consistent target raw 9 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=8) (db:=db126) (acts:=acts) (prev:=v8b62) v8b62Ok db126Ok h hl hr
def v9b0 := nd 13 0x23a8fac6dd303945e7f73100fb4362000 10 0x15993893993913a99518d943153a603020800273620222325223022343333200000000001002e900200000000000003fa0019e48957292000c713e6f4532271411090286fe2c92be9955d898d98c2712a74f005002080176054030033333202202222000001000001010031d00000020000000003ba0009ec8957a938034312e6f4334291411090087142a63da2732712b670b2a76f64c5c440406051d8414844880888040000000444445040504c44840d146a000279a255ca4c00d004b9bd10d09c5044240611d916cf689cc9c52491791451389041e5ea4444a41240800000924b20b24a209736e80027921d5ca2c00d404b9bd0cd09c544424060ab4b249ccad4ad09c4ad8a9d180618e160ec02392301b6db6000020002011460001000000000001dd000cf544ab949000a389737a19a138a0884814138a3394e24418b24493922694513aa272eccc952c43b300892cac42bb32808919991a198001008016e80000010000000001f4b00cf340ab9410010049f36229a138e8a8a0884c93894614d93a94394e1441f6d428069c4922d2640ca49044a400000200238c0002000000000003e92898e2895729200044dae6c4634271d14110986cd70829c7073162757056f36f24d111004444444444510ec4a84464000400444002222244442642069200000040000000007d24133c912ae52400483674d88a68503a28221304e29128ce4e491089a5144ea89c98c8c80c00cc5048880cce8880284c668806446a86000000004020006da00000040000000007d24073c906ae504004e127cd88a684e3a2a2213109eede4e4edc4eae0a4e27b5d61db5db4387375c6db6c924928a2492492492482a0d6920996489060124ffc49006c43321e141104018 76 0x892ee9083b1ee66fea8892eb8af706b3931648892eb0e41513319b298892eadeade89d9f185f892eade4dfe507993a8887e9101dd5af19685f887d7a57f5d1605d778887d77af05fe6a1136c887d775eb464e2d3e5f8836ea8703af3e9150d
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b0Ok : Consistent target raw 9 v9b0 := chk9 (tab:=v9b0) (by decide +kernel)
def v9b1 := nd 12 0xf13d66bbd9d07c560241f1f7000 9 0x71a4e64e2aa65a8bf4a2ca2e8917ee4b57ee1a494c65636db4db440ea666c8297240abd410010049f3d21948e8a8a088480caad938a8b2a996a139a8b9f75a6956ddb9255b76dc938dcb149240c008100000a43330414b920552209648324f9e90ca474545044260dece2c9cc9c4e34cf0e48b4913cb2dcc636d22544d20586c501184964925104a199b0025c912aa72400789674f486543a28221203060c4e24e65a66005a45a85ae8df60019bdc071b9a41244c20154a00c2001040260c0000002000000002cc1012e48957892001c493e7a43291d1411090285d64913ac2722752712732862a74694b35d4510a85251042aa088202e2220c0008424a0486464646444206523f40013c902ae5040040627cde8a644e2a28221203277a8bc4e24e64e44ea9668d28980244fe4c299279b016932000021800024028924920ae36a0002792055ca082489c4f9bd14c89c54504426177d19d16cf689cc9c4ad8a9d2491455492232941223b3102a888890000111201219199190815c8dd0004f740ab9418010189737a19a138a8a088480cb8a14e16498b139caa4cd938953a7001010403832812180199199901111111000000800000808018e80000010000000001fd0004f344ab9490012189f37a29a138a08848041599d613913a93893995394f1d6a6211000282714031111001611000105000002321124002322211003591a80019e48957292002c412e6f463227141109018 76 0x8939203c05bfbac06df8939203c05bb413d328893806e93735048b94c89380692de24d9a5828893002b162b9c78ad5f893002b162b54e079a8892fc78e077fe8b425f892f0dcc2e72e3fbcc8892eec077b303651c78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b1Ok : Consistent target raw 9 v9b1 := chk9 (tab:=v9b1) (by decide +kernel)
def v9b2d := ne 0x1de9d6138939a34a2f2599e4a20838d2a068a41240800000b251841649288268dfa0009e48357286002e013e6f453227151109018
def v9b2 := planBranch v9b2d v9b0 v9b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b2Ok : Consistent target raw 9 v9b2 := br9 (v:=v9b2d) (by decide +kernel) v9b0Ok v9b1Ok
def v9b3 := nd 12 0xebccfcb93a1d8736c85553a21f1000 10 0x6da4e6c32a524e2792a62bfc8b6576476c8dbfddb6b7236dca2d1a00000ec8db4914882d0d414831b0009328261204c367443322015140901837e7752738e72d98c92ef271448488491203c9d148a94910610496494492412412482acd414831f0001329200340c3e744334201409010082f17752738e72d92718c93ecb2ce2d938d61b100013452440d06a00408900009949209aa61f3a219a100a04803b9c3ba939bba1389e4977ba4224f1c35c8db7a090500070b6510349a828022400026524c278906ce8866640281202e5b44e67927f84e25de7bc7d929929b451cc3629001249449309459251449241426a0a408d800c9949001e261b3a2199100a048100c16a138c4d139b8f96943f9e44a2aa2492c92b255524a090548200c491491688288ccc0012e48950892001c4b3e7a432a291d14110982716972735176986ad38d3d92012d82badb6b6c38db401031199b20a5c902ae70492408034f4865a3a2a2822120324e2d1c4e6a2ed1e71ad3a79124e4b62aeb6d4db2e3689206232000000000000000b36404b92055ca09248124e9e90cb074545044240658389cc9c5a60e35ab5a5d45d12791b6ec92d6e190d2592200d8c001646d36d104e199b0225c922aa70492489674f4865a3a282212030c1c4e64e2d1e71ad3ad1ca2e893c8e3b246dc321a496491200d8c01b2369b688270c8000000000000002cd9052e481572824924493a7a432c1d151109018 76 0x89bdb628c1d8e6f53a889bcc1438d967ce96c889bcc1438d92036631189bc9da5b3a5566813989bc9c7f9a427f5d8a8897e77d512efa091828897c2ef26641b2c5124897c2e7087db711c50c897b15493ea66a7ea4c897b14cd5ee56259b0c
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b3Ok : Consistent target raw 9 v9b3 := chk9 (tab:=v9b3) (by decide +kernel)
def v9b4 := nd 12 0xec4cc1b108c070056539f1eb000 9 0x7b731b36536281857a4e27d819db6d90b40926c2c82410881a0dba0209e48157aa2802831266f433729141109010092748007ff80a2722713da71170b70f5530ce0008c88880088222222002a222000000000084486640864206b23500413c902ae5451250824cde886e4e2822120309c49d69504e27b493092492e8b7ea009ad900909249049200000004763684688270dba0209e487572aa092ac0066f4338271511090185854eb2732725842713da57f4925e7555955000485544110711511110016110050000000043554433204321038d00008000000000003ba0009e48157282892851266f4337271511090182723da3172712bf2b540b3c8d86e1241c600a26957134826881bcc0000200000000003ba0219e481572a2002871266f4337271411090201960e698271a9e273517a9c38d6ad4c50e4224cc24acaa466662686422039219b0225c922a050492489674f4865a583a282212032ef545744e4e744a4e25de79ac001808262692008000008001040ea60000000000000021a0a408c81cc9949308026113a219912900a0480804ba71e9139cf41e41779389e8a49201c6b8d920a241248240c660000000008000001a0a418ca004994930de06103a219910900a04808049bdc90499939c994981832b5138a78730311102136066644441454301021020900000000004000002cc1012e49150882103cc93e7a432e291d141109009 76 0x8a1d4423f6cc14e38708a1d3c589b6f93ca1098a1d3ac36de3213e9a88a1d395f64e63c206d08a1d39596645e34b5d08a0494699c813663b0c89fb44ebb0362b0259089d6dadb10903cf0f6189c195efa735a796a68
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b4Ok : Consistent target raw 9 v9b4 := chk9 (tab:=v9b4) (by decide +kernel)
def v9b5d := ne 0x3e4b07138b4ba8b939b4a38fa3b9c4000da0cb246d80d0200178c0000004000000042cd8112e491503824924421a7a432d281d141109019
def v9b5 := planBranch v9b5d v9b3 v9b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b5Ok : Consistent target raw 9 v9b5 := br9 (v:=v9b5d) (by decide +kernel) v9b3Ok v9b4Ok
def v9b6d := ne 0x139938a1a9c6a1a2199691e4b5c3498006308db6dbb1a688198c0000004000000002cd9112e491572820024493a7a432c1d14110902019
def v9b6 := planBranch v9b6d v9b2 v9b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b6Ok : Consistent target raw 9 v9b6 := br9 (v:=v9b6d) (by decide +kernel) v9b2Ok v9b5Ok
def v9b7 := nd 12 0xf2fdbcc10a5c8a26ef4ff380185000 10 0x491c94c639bb1393a997f970938a74110888a383129099911089811921008888891118889080888089081be82480087242ab949001e049f3d24948e8a0480804491939494c6397f3a9938970a27c4003530b092402290008008198c480010e48150092493cc93e7a49291d14090077cf74572d7d471e2722713ce2e67535598722224635332002022030043132221021d0490010e48151292493c493a7a49281d14090174322b32813ce2722712e42e245e0125e5422000484012414498612ca20a24924827ccc90010e48157292003c493e7a49271d140902018630775273a363fea2c37e271449e410ec248001a29154924212c12d124104904120a535052847c0004ca8984a130d9d10cdc805024040229766c903dff4f6c9c4d048056db6a924910049651048200dc60400000000000001dd0004f240ab9410490389137a19b960a088480804c003ff207d2ecd93fe9ed938a25d2c938949246936db60a401a6c6494412492413660400000000000001dd0004b248aa9510496389137a19b96088480804275a4924ba871389ed24c1fcd28926d2895b6db5c9246914481b8dba0009e5c157282892060066f433827151411090195a12732724925e75842713da57f4f0644ae466448446aaa8acaa688886442422049200010000000000007740013c902ae5051240e24cde866e4e2a2822120327484e52a92a72c462c4e27b30248e58d82494d02a32882410881d0dfa0209e481572a2002831366f45372714110901009 76 0x8ac1b5c38f8a2ca5b488ac1b5c38f85b3227918ac1ab4f4f3ddb1feb58ac1aaf8ff03fb0d8a88aab4cb813f2df185398a60525878e7cb3f69d8a5f38b54ff1bc7cc9d8a1e546696d930013a88a1e53028ddc4ae30d08a1d9940b4d3bfadef0
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b7Ok : Consistent target raw 9 v9b7 := chk9 (tab:=v9b7) (by decide +kernel)
def v9b8 := nd 12 0xf37db7bc09a87645683bd1bd000 9 0x2732723972713aa39432139345b68edd63f64b38075a0a3440c060040000000000001f4900cf270ab961001834b336291a938e8a088480c9d513ab6693994e38bb64b6522db55eb644a410d5a692893440c66f4900cf250ab96100180d9536291a140e8a088480ca9e36c15636b13893ab6694e365364ab333396387222222233356554422300000022003111121221103291e9201820a1572c24b305b2a6c5234281d14110982733aa27227546727129c59757157255555509534380661113170003065333202433321028d00000080000000003e92019e681572820030092e6c5234271d15110901953c27346727159727527257129c572577795070800111110771650044112222220211232200000000100035d00000080000000003e92018a281572834b31492e6c5234271d151109827128c3212722753132cb27329c4f77773170873110660653330340000321000024d00082000000000003e92018e2a1572c20010492e6c5234271d1411090296e358350e27544d6db3163c974b0900005b09248224902d18000000100020000550c4304982ae544d250c0acd88a70664e3a2822133526c1cc1b5255224e485cea66ec4e2ab30cea2228c0a224444442240444802262226422202022202022069a0920221c922ae50492489274f492583a281202010d389228944e44e279caa4a3a8bc0484ce80da4a67406d20000830001180da4914882a0cc90050e485572824920493e7a49271d151409018 76 0x8bffbedb4d5117de7a08bffbe0b775b9230f3c8bffbe0b775718adb858bffbdbb25c20af3a2f8bffbdbb25bd91706788bffbdb5271d389b5788b9f32d5d7b833370288b04c3f811a5e3019758ac2c4a2269a62a53a8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b8Ok : Consistent target raw 9 v9b8 := chk9 (tab:=v9b8) (by decide +kernel)
def v9b9d := ne 0x50a50dd08139173ba99e7138a2f4a04a61500a048004b24a2092081c8c810010e48506010493c491a7a49271e1401007
def v9b9 := planBranch v9b9d v9b7 v9b8
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b9Ok : Consistent target raw 9 v9b9 := br9 (v:=v9b9d) (by decide +kernel) v9b7Ok v9b8Ok
def v9b10 := nd 12 0xfdedafbbaa6b8e875656234117d000 10 0x77a4e44ea4e24e675893c93a9e29e20440011204554011044444005c440000418000010ccc85410c840da46a0002792855cb0e24c104b9bd4cc89c504424060ef49c89d49c49cceb16b97c59a93c40880024198a8208888800b88800008300000219990a82190819c80000040000000001fd0004f240ab941c498389737a919138a888480c15993913a9d613893995396720ba6085100cc405c41809494894c8849008c8408c40020000000000000fe8006792855cb0800c1c4b9bd48c89c5044240806519c9c4ea89c89d49cca7120d1f555465104054620940ca340ab1410010000736299a138e8a8a088480d138a33a4193993925196523f236d8ede8909d4485229a480200198de92818a281572834b21400e6c5334271d1514110994672713aa27227527329c5974758d754651202d3000002000000000090480651a0558a08008024b9b148d09c74545044240689cd19c9c565c9d49c95c4b295c93dddc205ddd81105dd9411048848c88004008b40000020000000000fa480628a055ca0d2c8124b9b148d09c74545044265bf8a5d76e4d09c9b289d66a66a09cca389c5977777621752311030eccc2ca02082062420204a200000040000000007d24033c942ae5840060125cd8a468523a2822120124e27544e44ea8ce4e65389069468faaaaaaaa72b0088622262e00060ca64048642047a3d24073c946ae5840062001cd8a6684e3a2a22120324e275491e4e65389069468fc8b6d7ee1232580eb6d051b688180de92819e6a1572c2003005ae6c5334271d141109019 76 0x8cb1328d09d872b6f788cb12f6aab1c6764b788cb12f64ac7c0e8fa788c00da86ac195e8c5078c00da86ac14e5091508c00d75e4eb819b642f8c00d75e4eb3a0330788bffc87fb7a36a338188bffc0e383234fc9b078bffc0dd847e1645e2f
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b10Ok : Consistent target raw 9 v9b10 := chk9 (tab:=v9b10) (by decide +kernel)
def v9b11 := nd 12 0xdddc63ab68d06ea53f37617d000 9 0x922ae24e6aba4e2876ac87c5a456691b6dacb8db48902b9800001000000000059b202fc902ae5049240925cf4a44e3a2a2822120332527224e7268fb53a660e4e28e319222e82892a3088208440ba666c809f250ab961001804973d29148e8a088480804ab3494a1d139bed49a138983a2d8fa0004e3404924824db6c071b40104004100983330404f92854030964c124b9e948a474504424021d15b61f509cc9c50ede31b25f69366873333446444433111111311000303305001432243332103150cd8013e4a1552c249304b2a7a52281d14110901849127327143b56457155d3f601b1330246c924824920000314011a0246da209d30000020000000000b36015f92055ca0924c124b9e9489c74544424060acc9cd0ec9c50f0c84c28f986d12421604d291a09a440b46004000000000000166c80bf250ab961001824973d29138e8a08848100c9de93924e93aa789389399d624f260a18cd088a18cd089919d9999915111104c84040a047e8002792055ca0e24810039bd4cc89c545044240657592449c97c49d59a89c49cceb16b95122226450c66844c8ceccc8a88826422042200000100000000007f40013c902ae5071240e25cdea4644e2a282212032e287544e736b33054e5384e28eb3b646c925a063208241088180dfa0009e6a1572c30030312e6f52342714110901009 76 0x8cbbbbb5352014275788cbaacd69e0fde27d188cbaacd69e0b64a49618cbaa2625dc38ca20858cbaa2120c2a0564b788cbaa20c0d89ac8fa788cb24c363173bafd6508cb2490dd41276275788cb154289fd00c1b898
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b11Ok : Consistent target raw 9 v9b11 := chk9 (tab:=v9b11) (by decide +kernel)
def v9b12d := ne 0x77a4e24e675893c93a9e27f624012626d0242492092000000046da344688260dfa0009e4a3572c60931c00e6f533227151109018
def v9b12 := planBranch v9b12d v9b10 v9b11
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b12Ok : Consistent target raw 9 v9b12 := br9 (v:=v9b12d) (by decide +kernel) v9b10Ok v9b11Ok
def v9b13d := ne 0x53c48f2714832734a329c47e46dbc180249246dac01b25249044a40000020024cde92818a2a1572c3493045ae6c5334271d1411098
def v9b13 := planBranch v9b13d v9b9 v9b12
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b13Ok : Consistent target raw 9 v9b13 := br9 (v:=v9b13d) (by decide +kernel) v9b9Ok v9b12Ok
def v9b14d := ne 0x4002c1c054b113918b138caa4a9a6586750002625002211111100141110000000000333233033232103590a80209e481572a2092871366f453727141109008
def v9b14 := planBranch v9b14d v9b6 v9b13
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b14Ok : Consistent target raw 9 v9b14 := br9 (v:=v9b14d) (by decide +kernel) v9b6Ok v9b13Ok
def v9b15 := nd 13 0x21cef336c42de13967fc2dd9004438000 10 0x5842742724a32755882713a458c4c4444409440889a208aaaa9ab8ab2a99989a19889910816880004000000000001f4940cf240ab9412490200336299b938e8a888480cb3013a251ac41389d22c61f6d8ad9a4648e532365b25a440c660004000000000001f4940cf240ab941249022d336299b938e8a088480cc0bb6493ac0b1389d21d31f6d8eca436da6d6cb8d9288168c0800000000000003e92019e4815728249205b226c5237281d1411090192735842745712722755a22713a44f7777287010000002330555525605422202300211029d00808080000000003e92019e48157282492049266c5237271d1511090194432733212742722753a42714424c388b2a191091080788044010000000000120900ca240ab1410010249336291b938e8a08848100d13acb349a40b1394eb949938a36d88b69ad19f14513632016882881c8c08000000000000026920186481572e2003809266c5237291d11090100996656658d44293427581627227129354ccccacc33b0000002aaaaaa801999999801a18010080810080001a88040000000000000134900c3240a80716c9c249336291b948e888480413913aa872569389d2251a5622db690280aa6924092490523c0000010c2a8a069105299d24071c906ae5c49271800cd8a6704e3a22120304e8cc0b184e2748946b107b6da450154d242924807240000008551401b488270c0008000000000002a92818e481572c2493845a66c5337271d11090186d839e2758178012713a46c98164d55551587222222111111122000002022061524244322102ed00800000000000002e92018e481572e249385b226c5237281d1109018 76 0x8cee4c58097fb1f89788cee4c520ada7874ca08cee497ffdb7f45fdad8cee492fac1e6d228a08cee4929ad7e144d7a08ced3a51150e37230408ced3a511509bd9fc898ced3412eae14ed05788ced32aee1e469b22a08ced2fdcd4c1e59d3ad
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b15Ok : Consistent target raw 9 v9b15 := chk9 (tab:=v9b15) (by decide +kernel)
def v9b16 := nd 12 0xa2a88269e6215a45273951cf000 9 0xffb54702c4e84ea7464e27db6d88b6da6b92486224b21160a207230200000000000000fa4806792055ca0924812489b148dcb074442404026a4aa8c9cdf690e0e449c4f8636db5b65c6c9401041005730200000000000000b36404f92055ca09248124a9e948b0745044240402583aa489cd0e2a8df68e449c51ef9125b6db2d24912ab06184b448208249208f30200000000000000934444f92c54cb0924d124a9e948b0744424040213509406282d8a6704e3a2a2822120349a84a031416c5337271d1514110901a4d425018a0b6291b938e8a8a088480d4b31d4c9a13a949a21139138a38d4c6da0400169810000000000000048240328902ae5040040124cd8a46e523a282212020152cc8852684eb02c4e45264e28fff3f8c6db4dad971b440281040d260400000000000001f4900cf240a80416c90249336291b948e8a0884804a8713925193aa561389d2256a3ffff2bf69136db4dd6b6cb8d92881c8c0000020000000003e92039e483572824920c0066c5338271d151109019 76 0x8d3048859729ed7ee6d8cfdbb0b202b9483b458cfca167f73585c11458cef675f3b72a5d96508cef65fb3275c0bb3788cef62d2d5147be52a08cee53f43e0445e5a408cee53f43dffcc626898cee4dbc127c9716c50
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b16Ok : Consistent target raw 9 v9b16 := chk9 (tab:=v9b16) (by decide +kernel)
def v9b17d := ne 0x14389c928c9d52b09c4e912b51ffff95fb48db6d375adb2e364b4881d4de92819e4c157282492040066c5338271d141109019
def v9b17 := planBranch v9b17d v9b15 v9b16
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b17Ok : Consistent target raw 9 v9b17 := br9 (v:=v9b17d) (by decide +kernel) v9b15Ok v9b16Ok
def v9b18 := nd 12 0xd2bcaeab19468c97335473931ad000 10 0xacca9c9c49cc9c89d62ee2b91b6980009246fa6d853000000430092402892412c614000cf244ab9490006389f37a32299138a0884c26a1280c405b148e0dc9c7450442406aae89cc9d15c49ca534eaa5425389c553332d23022666ccccc2ce6ca282666420044201000100000000005d240304902ae5449250d0ccd8a4706e4e3a22120332d68844e72d44e44e26ae3440001e32004000000000000d0480600a0558a0c08c124b9b148e4d09c745044240293509406202d8a470664e3a282212034a1cae24e5038fde4e66b6da82449261863489440a26000004000008000174900c1260ab971249c302336291c19938e888480ca9e45d1389ca13999093945496527bbc3ab8a08800003b28a20199819088810680040000000000001f4900c1150ab961000834b736291a9a138e8a0884cc051394dacda20a1d21389f0cc09239646db241441048200c660400000000000001fd0004f240ab9414490389337a91b938a088480804c0040513920a4dacda1d2138a3be6926db693a924924098620d124104a251048981000000000000005700411c902ae5c51270e24cdea46e4e221202010f2344680947cf0c80a4e27ed4864901520026db69b60c48004c649441241048290d414811b020972c241304c2674523220140901008 76 0x9ac8a9b31d47821fea890102844a962e303ea0900f0ea1806cd4414a08f21c7ee05d3748aaf88f21793249155b56bf88f205f8f201f4c941f88e33111db9dd06735788d9fdf9d262c6e4a7098d9ec5f9fd365f87d098d3f42c35a290a5c9e1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b18Ok : Consistent target raw 9 v9b18 := chk9 (tab:=v9b18) (by decide +kernel)
def v9b19 := nd 12 0xc4cbcfa378416844be3381b5000 9 0x15332d4fa04e4e54f964e27964922a84922828d0091040170c0000001000000002090010c01d572c24930493e7a5b49271d140901009980b24bc62b629a91a138e8a088480d29e241939a4793aca5a3f4a494e26aaac43a8b0880028a20199809080de814900c5150ab961a49822d73629a91a138e8a0884ccbb2e29399394b013acba1989de138ab30aa66240eaaaa6ac666a6862020422040a00000020000000004500013c942ae584005ce27cdea88a644e282212012bac4e24e64e493a4ea9e254e8e1b243d8dadb65c24b288000180c0000200000000002280009e4a1572c38930400e6f5344322714110901972aa8b272a8a3e273b2e42714491224fd4248a11105a251041206930100000000000000824004310115ca4820f024f9e929249c745024040256c09c4a1920c9c89d49d09d91f58d4688084c000004000000000200e0190481562822420401e6c554532271d15141109a5b02715ad59727227527427647d5a8d100f18000012000000000401c0320902ac5044840927cd8a88a644e3a2a28221344e2b8cb7e4e44ea4e8b7c4ecb78b74a88833811809000087650331340131210201028e019e4a1572c2000c45be6c554532271d1411099 76 0xa17c06acfc1f634fc28a11bc4e597f28a33c2fa11bc4e597ee10b08789e4b521c96e7924f2289e4a935092900d278d09de606252a563e9b40f9d9ad87aad448c78b979d9ad55245cf9fe9dbf9d99bed185a944324bf
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b19Ok : Consistent target raw 9 v9b19 := chk9 (tab:=v9b19) (by decide +kernel)
def v9b20d := ne 0x1721bbce509c89d5ba5b9d6e91b6df12001ac612481248144c0000010000000002286019e4e1572c2202c69766c544533271d1411099
def v9b20 := planBranch v9b20d v9b18 v9b19
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b20Ok : Consistent target raw 9 v9b20 := br9 (v:=v9b20d) (by decide +kernel) v9b18Ok v9b19Ok
def v9b21d := ne 0x9a84a031436c52372c1d1411090100a
def v9b21 := planBranch v9b21d v9b17 v9b20
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b21Ok : Consistent target raw 9 v9b21 := br9 (v:=v9b21d) (by decide +kernel) v9b17Ok v9b20Ok
def v9b22 := nd 12 0xe1ec71a9f91c71e53c39c1b2135000 10 0x4e24e69dea048bc5886e3492449240000004a30000000000400000e488c27921d5ca78240f04b9cdbd0cc89c5444240649c49cc9ca02c9d6100a9cfb245bab6d97092ca20000002e180000000000002007000633c912ae52712008244e4de88644e28221203277a4e64e4cd04eacf04e254e8912007049d24114a92113400001000ea60000000000800001c90184f240ab949c48020913937a199138a888480ca5e15393993913a9389e29ee3752634400a8c000000000000004213000944815728389603120706f4332271514110901a83a3b62732729d42759da2a72714c4444508605c191109148908c84444440440409540000000010000000e00002792255ca4825b0c481c1bd14c89c5044240260e89cc9c9fc89d60d09c4a9cef531115318122755535633534311121101e500000000000000043810009e48957293897c0120706f4432271411090194bc2734d14ce27145e3c53c9319c52b248db64944813cc0000000000000043930009e4875729f897c0120706f4332271511090193b72732723d72753d32712a73c54c54e0489d5454d58cc54d0c44444484408140000000002000000e4c002792255ca4801f1c481c1bd0cc89c5044240a5c02b0ea102d8aaa88a644e3a282213492329687726a4e2584a40809b2524400f0c091017e4a1572c249304dae7a5352271d141109019 76 0xfea5ae66ad10e4d2197fea59d8b103f5934160fea59a91d9b6018a727fe4bc803a9dbd583af8fe4b0e41d0ced0cb561fe4ab159b76f1e6ab31fe4aae6080e5c6c10f8fe4aae5a8240f468c41b2b627e5e176cfbd2bfa1d6a93c7e5a84a4d78
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b22Ok : Consistent target raw 9 v9b22 := chk9 (tab:=v9b22) (by decide +kernel)
def v9b23 := nd 12 0xd47b4795779b63e4362ee186000 9 0x1d0e520d649ca715c849cdbf8c18b5c9c5799999a888d48043319b3b32a8aa0899080811c800000100000000016288211244aad49201e049f3dbd21948e8a0884804ba1ba1139139b66938b8fa0fb91390aaaaaaa99999cc22208aa8b80183299a19081168000000001000000162c0011244aa9c9201e059d3dbd21940e8a088480c9db9392111399569a616b938a0fa622219804088b2233b319a181aa190800010e800010000000000016288031044ab949000e249f3dbd21938e8a0884814d24d2893abbd39ad269389e4d2490590012a92893080488200d668000000000000001a02518d808481413092261b3bba2199100a0480804d379392063fa1389604681001c30200000000000400848006502055c20a2401c489c9bd0cdc9c50442404029cd68089d67fcf827d0bdcb749c5355555488040a1c000cd54d9484050c44840404409f40002000000000000d052086c00240a4900f030d9d5d10cc8805024040267bc9c9fd09c490e100132000000000000001084c082510055ca8e25a0c481c1bd0cdc9c504424040292fc9cc9c89d51649c4d4011a201b30000000000400000848802502055c20e2401c4b9cdbd0cc89c545044240692fca0d7549cc9c89d51649c51f5004688084c000000000100100212000940815708389007122726f4332271514110901a 77 0x100877ddc551bc711f378043b9b40a69f787b2dc021dcc47125655e725dffde769dbd44972ddd0ff944ac454c608702b87fc9e07ad23edf1d85dbfce57a4befd7369b225fd4d9013ac0de72972efea6b43502ac104d127
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b23Ok : Consistent target raw 9 v9b23 := chk9 (tab:=v9b23) (by decide +kernel)
def v9b24d := ne 0x27327296127597c2a72713c932244692452a4a268924920819cc0000000000001003800319e4895729209007122726f453227141109009
def v9b24 := planBranch v9b24d v9b22 v9b23
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b24Ok : Consistent target raw 9 v9b24 := br9 (v:=v9b24d) (by decide +kernel) v9b22Ok v9b23Ok
def v9b25 := nd 11 0x662bcb5a275b2f2ee3e83e800 9 0x34146594415f9ed0c9c74504424040293509406282fef4864e3a2a2822120349a84a031417e7a43271d1514110901a6828c42882bf3d21948e8a0884808053f249fca1939139ba1ca0938a25d2e11c804aa4a24914d2040be600000000010000016208691240aa4512c94249f3f3d21948e8a0884804bf2bf51393f4139be23a1938a25126720027126924c2ca040b6600000000010000016240c91240aa9d12494259d3f3d21940e8a088480cb4146594415f9e90c9c745044240806a20a4acf20ef6f486583a2822120201530524379077c7a43271d1411090100a 77 0x100e61a2d44c449b7cdf80729a732ed5d070e4bc0394947e7e0dcf0e6fe01c82c8210e67b882bf00e41641086ec440da8807205e66413761f266403902dd9dfb430afafe01951821ae77ede223700c956697e37272a9ce
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b25Ok : Consistent target raw 9 v9b25 := chk9 (tab:=v9b25) (by decide +kernel)
def v9b26 := nd 12 0xba6b2998e7b466d50737117a000 9 0xef54b34b04eb4af4ad4aa4e28b6d492abe0006eb8c1080249441007230000000000000100d812086400244a4984f1309221d10cc8805024040253509406286fcf4a44e3a28221202014fc955e4e6e86fbc4e26ad892292492298402088205630000000000000800800075892055cb8924e124b9f9e9489c744424040260e8ed89cc9ca5949d6624a9c9c5342181706442452423211111101101c500000000040000003a80009e48957292096e3130846f45322714110900983a7142732712702000910000000004000000483200c0902ac5848060125cf6f4a44e3a282212020144e64e44ea83107a4e268b1a200326000000000080080100000ca040ab841c48038913937a919138a08848080513953713ad3b9389539a44a452a89a000001040028980000000002000004000633c952ae5a71220e244e4dea4644e2212020126f72904e528ee424e728c60d1444e2accccc4466000198d9d955455044c840408242000000000000000b14400a92254a24940f224fa09e90ca4745044240260e89cc9c89d4ed8a9c9c4f88b1a200084c00000000000000424100094481572c389f03120706f5232271411090100a 77 0x1096f75c503da86629bd823358dd1be9cb957fc41196605c3b7621a17e20871b29d3e5c2cf7723040a1955848099fc18781142067cd7e19da3b04089c9cb1c81893c75820405dd2221f96293fa701cd549e422bf8eb131
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b26Ok : Consistent target raw 9 v9b26 := chk9 (tab:=v9b26) (by decide +kernel)
def v9b27d := ne 0x9a84a031437e7a432c1d1411090100a
def v9b27 := planBranch v9b27d v9b25 v9b26
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b27Ok : Consistent target raw 9 v9b27 := br9 (v:=v9b27d) (by decide +kernel) v9b25Ok v9b26Ok
def v9b28d := ne 0x1a3175c9c89cc9c507cd2984b440084c00000000200000020590460481562824020093e7b7a43271d1514110901a
def v9b28 := planBranch v9b28d v9b24 v9b27
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b28Ok : Consistent target raw 9 v9b28 := br9 (v:=v9b28d) (by decide +kernel) v9b24Ok v9b27Ok
def v9b29d := ne 0xbac9224e54cc4eb4e875893c4e24e6a938640611400666467446454332101d10280009e4a1572c38930712e6f53523227141109019
def v9b29 := planBranch v9b29d v9b21 v9b28
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b29Ok : Consistent target raw 9 v9b29 := br9 (v:=v9b29d) (by decide +kernel) v9b21Ok v9b28Ok
def v9b30d := ne 0x2732742722753a44432714163213245444094231101821702065502322542202321024d00880200000000002e92018e481572e2003849266c5237271d110902019
def v9b30 := planBranch v9b30d v9b14 v9b29
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b30Ok : Consistent target raw 9 v9b30 := br9 (v:=v9b30d) (by decide +kernel) v9b14Ok v9b29Ok
def j10 := hybridNode acts v9b30 db126 9
theorem chk10 {tab : MapTree PlanNode} (h : tab.all j10=true) : Consistent target raw 10 tab := hybridLevel (T:=target) (raw:=raw) (k:=9) (db:=db126) (acts:=acts) (prev:=v9b30) (tab:=tab) v9b30Ok db126Ok h
theorem br10 {v l r} (h : j10 v=true) (hl : Consistent target raw 10 l) (hr : Consistent target raw 10 r) : Consistent target raw 10 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=9) (db:=db126) (acts:=acts) (prev:=v9b30) v9b30Ok db126Ok h hl hr
def v10b0 := nd 13 0x5bb6aa9302851b8b96e49173689408558000 11 0x27471c2722752712732832a770b8315522200090882a082222002e2200020c0000084482a0864205f23500013c912ae5271278825cde88644e28221203077a97e4e24e65068b29249968d89004fa1a212482480000008b4344688210dba0009e4875728e093fc12e6f4332271511090182b32722752832712732b52a73c34c484040604c900c84488009c88044081800000444444c444454444c4444c4850404c44448412946e8006792255ca4800f1c4b9bd0cc89c504424080649c4eb09d09d92449c89d4a1922513513173331d14c8aa82219314c90aa82218880c18a88808381820030928121919191919110822c8f4f00cf240ab9410010049f362299138e8a8a088480d248938a2593913a93a22693b1432262a64e4c2400646044c26621ccd9801544466661dccd98015444cccc00d0c4ccccc000c0800040000014046a3806792055ca09b48924f9b114c89c74545044264a70c59c51b0c9d4ca662c9c9bcc9c4a297221210a088200400002216912509821dd1109c01cd1c8888888009888801404100c0804000404013b40000008000000000fa582679a255ca48009024f9b114d09c745044240249c89d49d09d8acc9c49cceb0a68a1cce97b0b083001b1a198833198d0498888800c09888000838001800330892801219999108802348f49c4cf244ab949001626d7362319138e8a088480cb8c9d636393913a943361b8536226cc220c022222222cd0e22a0824442204224a24000200220002c222a20282222262224208ea3d2c133c992ae524005852ecd88a664e3a282212032b90dca4e24e44ead8ed8650cd889cce00c004444440cd9d94104c8480844880000004000ae42a1826793255ca49a4b1a5d9b114cc9c7450442609c4eb12449c89d4a1913522513131126106103638112016171250413212220223252201000000304000161215101413111112104b51e92079e48357286002e093e6c4532271d1511090192713292742762b32852722842752862af5e5653633060a0000669054320555553358005455333353733003233300605040302000101004ad00200000000000003e8e099e48957292000c493e6c4532271d141109029 76 0x892e8c2021ba54639f8892e8926eb30fcb9fbf892e8920ec90a3e4ebf887e6c3dea068de2376887e6c3dea02145efbf887d7758b5bfaa532df887d5594027cfca928f887d53badbd2fd55107887d53badbce83d1d50887d529ac1107f1f976887d5294c26bacc74bf
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v10b0Ok : Consistent target raw 10 v10b0 := chk10 (tab:=v10b0) (by decide +kernel)
def v10b1 := nd 13 0x23a6fdc6f0afa94aa8b336691243be000 10 0x9ce88cbc27c1dd4f249c4f6a42a42d08055daf26d8a900098c92882482412c6a0a418d80049949309e261b3a2199100a0480804307139a1a548b8ed491c6938a25d224849004a8941243246936d92f36d8489a49b19288209208248368ccd9112e491572824924493a7a432c1d1411090100927349127141d55b44a5173da03a25b4091b72db640246e9b4c0592492050031800009681236da6d1075199b20adc902ae5049240927cf4864e3a2a28221203271a4e718ee3b25260c5a84e28da44921b0ba2eb742a6db1a489994a8264924a4aa84b28824824a20da3336414b92255ea4800f024f9e90ca47450442404024c1631c9cdc764a49c4b50f228000a44e0aa54d16b4d80e36c040800804619982025c912a9124b279927cf486523a282212010e8a4e6fa84e283ae3ee3ce3a8b7d6db96c91d36985922b0d8c0096a8db4411a666c0097244aa9c9249e259d3d21940e8a088480c139a0e95993894096b9691e40092e46198a44c2292020048c00261059269a4966105924925106a999b202dc912ae5240078927cf4864e3a2822120403277a4e44ea9224e24e65068b2924996acc22000932cc882a0888cccc8822aa008822c22003022222200c020e00000000086cc882a08664664420a7a3740013c902ae5071240e25cde86644e2a282212032e387584e44ea4e650d2a92f054e4e2a88989090c8c098129899911b999091931111108088988090a8a0889890888880888880808888826a8fd0004f244ab9490016189f37a299138a088480804b8e19893993913a943138caa4bc26711000282712061111001511000104000003332130332102f91a80009e48957292092e713e6f453227141109008 76 0x89bc9c7f9a3d9fb1e28897b14c7604029d8f8c893915717534a97c9bf89380692de24737d15f89380692de1ff9f9da88937fc1e9dd821f74cc8937fbc84d9e41e4ebf892fa2ca14270b7c9bf892ee9083b1e80477df892ee9083b1a06c4428
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v10b1Ok : Consistent target raw 10 v10b1 := chk10 (tab:=v10b1) (by decide +kernel)
def v10b2d := ne 0x1c50b24f689ccada6be630a9c9c5317112121810761253113323332112222222111111012101411312111110111110101111104951ba0009ee89572930034312e6f43342714110901009
def v10b2 := planBranch v10b2d v10b0 v10b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v10b2Ok : Consistent target raw 10 v10b2 := br10 (v:=v10b2d) (by decide +kernel) v10b0Ok v10b1Ok
def v10b3 := nd 13 0x5cbe9dd271826b7e574294d380909434a000 11 0xe384e44ea4e683136b4e27584e29c4199110041980112a99999911b999111193111110088a18128a190888081890880819082428fd0004f250ab961c498389737a919138a088480804a4893a13913b13aa51938a851399d6241aeaaaaa84aa9510c8846a9510c88554d645615554d4dcc4d8cccc5510c884040f847a4e06792055ca0924810039b14cc89c74545044240692449d09c89d89d55c49c5ac09cceb165d75554a9465424222b106cc354a886442aa6b22b0aa6a6e626c662a886442207a200000100000000007d24033c902ae5049240925cd8a4644e3a2a2822120344e67544e44eae28fdad953525384e2aaaaaa72a20b06cc244828e66626ca2224640222486020420620202042073a3d24033cd42ae5840060125cd8a4684e3a28221202014a78e2887e4e64e4fdad944e25389eeeef0c4e4a44000000eee2c44aa0066666646006866444444400444002020204020002020095a3d240314542ae5869660925cd8a4684e3a2822120124e44ea9224e24e6758906946a149cccc2c20c006c686620ccc22aa00886662222220226302200000000060e000c6642a0866642097a3d240f3c946ae58c9263801cd8a6644e3a2a22120324e84ec9224e24e6758906946a149cc2c20c006c686620ccc22aa0088662222200302622000020e0006000c66422aa008866642095a3d27033c942ae58492608b5cd8a6644e3a282212032f244e4d8e4e24e6758fdefdafd89ccccd00c0800666660cccaaee008866c2226202662e22000000006000c6644a008866642091a3d24033c9c2ae5849260d2ccd8a4664e3a2822120324e84e44ec4ea9224e24e6758b2eae2d60bcccc2c2a20c08006c68620cc66233200ee6622222200342632220000021000060e000c66422aa0088666420ada00000100000000007d24033c902ae5049260925cd8a4644e3a2a22120324e84e44ec4ea7585664e24e659664287cbaaaa28a06a46a2880664220344320210040ec4c24804644cca4424804644207ba00100000000000007d24033c942ae5840060925cd8a4644e3a2822120403552ee388904e45fcea679c4e28bd224cc2a0524894128120092d1251049048240cc90010e48557292493c493e7a49271d140901008 76 0x8cb12f64ac772ee3ff88c00b5c2b8c08154c678c00b29a5b5f3c7eb8f8bffbdb5271cd272eaf8bffbdb5271858efaf88bff9c1f8fca72922678bff9c199125390e58f8bff9a174d2babf19208bff98f732692dbc18f8bff98f133c8d4e708f8ac1aaf8feff1b61e28
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v10b3Ok : Consistent target raw 10 v10b3 := chk10 (tab:=v10b3) (by decide +kernel)
def v10b4 := nd 13 0x289b20a810b7cd7c49953ae1424550000 10 0x557d5a139139bf23a1bf4138a24d248f4004b24aa4924915130900922080449800000000040000058923ac4902ae5449250927cfcf4864e3a28221202014e870744e44e683f510e28e425ae4e2acccccc884466000110cd1d1088c8498c840550844c84040440c640000000008000000b16411892255ca4900f024f9ede90c9c74504424040289cc9ca9bc9d6a0c9c4a9cf224093a4822952422680000200000008041048180000000000002007240633c912ae5271200e244e4de86644e282212020150744e64e53de4eb3da78a54e4e29888a98c0803aa8a9ab198a9a1888808908888880880808817a80000000000000021c98004f244ab949c4be18903837a199138a08848080524893913a93a13b1d6241ca5938d5c939aeaaaa8c8ce84046941568e646214ccc4dd444c5855550c88400c840a4806792855cb0924c116b9b14d48c89c7450442406a5dc9c89d49d09d8ca5ba65c09cd6e89c5755554894674202234b302888868e266686c62020a820624206220000002000000000451c033c942ae584485c927cd8a88a644e3a2822120149224e24e84ec9464e4a1454e4ea98881844822817111114332001444424612224252111141321032100000202000000002293819e4a1572c24930448e6c534432271d14110901a2862b32712722752742762a787d87c5445041040403042420504e445244444504e4440c2a4044000020844002442002622442208f2051c133c912ae52400189b7cd88c8a644e3a28221324e70144e8fda4ea8844e502c7484e2a88888298108820016666267163662221252211200143100132101010039100800000000000003e92019e48157282492049266c5237271d1411090100a27327427580a4427ed2728163a42715666664262922161011144444422481143222222211272615152200114211310101312101111104cd00800000000000002e92018e481572e2493849266c5237271d110901009 77 0x201c816ecefd0590087f00877311c4952f515ce7f52cd45ed886484dd3bf92ab96a090239015e142374043493359f871e9d99bba91e3458a683f4ecc7e6e8cee69bf773a685c4cfe925121dd2fd19dc92535af26943a408ced2f86848325df320
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v10b4Ok : Consistent target raw 10 v10b4 := chk10 (tab:=v10b4) (by decide +kernel)
def v10b5d := ne 0x1c709cd0e9fb5f690ec9c4fec91240c9004b6db4cb6d24912aa4818900498d120a209208248344ccd9017e4a1572c24930492e7a52271d14110901009
def v10b5 := planBranch v10b5d v10b3 v10b4
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v10b5Ok : Consistent target raw 10 v10b5 := br10 (v:=v10b5d) (by decide +kernel) v10b3Ok v10b4Ok
def v10b6d := ne 0x80027240c9af80a9b23da27146fb6920db012023724894d2449a4924902d804d40d8892c825120828838cdba0209e481572a2892871266f43372714110901009
def v10b6 := planBranch v10b6d v10b2 v10b5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v10b6Ok : Consistent target raw 10 v10b6 := br10 (v:=v10b6d) (by decide +kernel) v10b2Ok v10b5Ok
def j11 := hybridNode acts v10b6 db126 10
theorem chk11 {tab : MapTree PlanNode} (h : tab.all j11=true) : Consistent target raw 11 tab := hybridLevel (T:=target) (raw:=raw) (k:=10) (db:=db126) (acts:=acts) (prev:=v10b6) (tab:=tab) v10b6Ok db126Ok h
theorem br11 {v l r} (h : j11 v=true) (hl : Consistent target raw 11 l) (hr : Consistent target raw 11 r) : Consistent target raw 11 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=10) (db:=db126) (acts:=acts) (prev:=v10b6) v10b6Ok db126Ok h hl hr
def v11b0 := nd 13 0x13b48ef3e798dc973391137c5f8000 9 0x27427227627571c43f7edab62733ac2715e6664640436323316101116664400332211444444334a11494433333438331137333611544003322111543110101410131211101011106cd1e92019e4a1572c24930492e6c5232271d1411090100a27330544871c71d41d2713ed22486c205c6e050c9126912b2483690049b112ca20920920c53336415b92255ca4924f124f9e90c9c74504424040249c89d49ccb21c726be790a0c9c5310cc8881100c098cd0cc88e0cc8908c9c88888051000c09854c8445040c4844040c8411746e8002792255ca4e24f1c4b9bd0cc89c504424040249cc9d09d92449c49c89d4a0d12d1291257dc5c5841c2801dcd9c41dddd9845540110ccddddddd9845540110cc45c544400644c5444444401c100420000c100000001ddd9845540110cccc8cc8841e747a4806792055ca09248124f9b10cc89c7454504424068eb09d09c89d9c709d5b0e1e89ccca4a189c59112baa3a20b880888939592ca30aaaaaa22d08acaaa2222a42208a322213aa902213088888912aa2089080a880a0988880808890834c8f4f04cf244ab9490016049f362299138e8a08848080538e14113913a93a13b361c3d1399389432ea9290e8cc28040002a86520dc11110cd180110ccd0d4cc00ccc00410040c080004011046a3826792255ca49b4b924f9b114c89c745044240249d09d9c709c49c89d4a0ca9db09b055b8b883801b9b19883bb30a8218888800c8988800084000180039308aa802219990821c8f49c4cf244ab949249e26d7362219138e8a088480ca4893893913a941a25a25224a3f3c8e07ef723ff8d11b2492096692000000c4007f8d11b688318de92079e4875728e493fc93e6c4332271d1511090192732742762832b32712722752812af2805e626252060a001615111666524031226242200291124220060302080011030001161512141013111717111616151214101311111112106cd1e92099e48957292003c493e6c4332271d1411090201a 76 0x8bff98f133c3f53b60f8937fbc84d99623943f892e8920ec8bc43943f887e0c569b73d1d3fd6887d5294c26b469edf6887d5294c266cd1ba3f887cf5aca9071abb00f887cf2b3727dc3115d6887cf2ad73dd6a3c4d6
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v11b0Ok : Consistent target raw 11 v11b0 := chk11 (tab:=v11b0) (by decide +kernel)
def j12 := hybridNode acts v11b0 db126 11
theorem chk12 {tab : MapTree PlanNode} (h : tab.all j12=true) : Consistent target raw 12 tab := hybridLevel (T:=target) (raw:=raw) (k:=11) (db:=db126) (acts:=acts) (prev:=v11b0) (tab:=tab) v11b0Ok db126Ok h
theorem br12 {v l r} (h : j12 v=true) (hl : Consistent target raw 12 l) (hr : Consistent target raw 12 r) : Consistent target raw 12 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=11) (db:=db126) (acts:=acts) (prev:=v11b0) v11b0Ok db126Ok h hl hr
def v12b0 := nd 1 0x0 1 0x27327427628271c4482724472752832715e656505363a3316101116660543215565455335911545533632353833113233366600554433221117531161015141312111010111069d1e92099e48957292493c493e6c4332271d1411090100a 76 0x887cf2ad73d88a90a56
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v12b0Ok : Consistent target raw 12 v12b0 := chk12 (tab:=v12b0) (by decide +kernel)
def rootNode : PlanNode := ⟨[],ps 0x20000820008080100022011,codes 12 0 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 13 := root_plan (T:=target) (raw:=raw) (k:=12) (db:=db126) (tab:=v12b0) (acts:=acts) v12b0Ok db126Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t5_5_18125922

namespace MonoConclude64141

open MonoFront64141 (W Row obs legal circuit_reach)
open MonoSlice64141 (Lower)
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def raw : List W := [31, 992, 31744, 1015808, 32505856, 1082401,
  2164802, 4329604, 8659208, 17318416]

def target : W := 18125922

def pointRow (r : Row) : Fin 5 := ⟨r.val / 5, by omega⟩

def pointCol (r : Row) : Fin 5 := ⟨r.val % 5, Nat.mod_lt _ (by decide)⟩

lemma obs_inputs : ∀ r : Row, (raw.map (fun w => obs w r)) =
    oneEach (pointRow r) (pointCol r) := by decide +kernel

lemma obs_output : ∀ r : Row, obs target r =
    Nat.testBit 18125922 (5 * (pointRow r).val + (pointCol r).val) := by decide +kernel

theorem finish (lower : Lower raw target 13) :
¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18125922 (5 * i.val + j.val)) C) := by
  rintro ⟨C, mono, _back, small, correct⟩
  have lg : ∀ g ∈ C.gates, legal g := by
    intro g hg
    simpa [legal] using mono g hg
  have ev : ∀ r : Row, C.eval (raw.map fun w => obs w r) = obs target r := by
    intro r
    rw [obs_inputs r, obs_output r]
    exact correct (pointRow r) (pointCol r)
  obtain ⟨bank, hreach, havail⟩ := circuit_reach raw C lg ev
  have hlo := lower C.gates.length bank hreach havail
  change C.gates.length ≤ 12 at small
  omega

def explicit : Circuit := ⟨[⟨.or,[0,1]⟩, ⟨.or,[10,5]⟩, ⟨.or,[11,7]⟩, ⟨.or,[1,3]⟩, ⟨.or,[13,4]⟩, ⟨.and,[14,5]⟩, ⟨.or,[15,2]⟩, ⟨.or,[16,6]⟩, ⟨.and,[17,12]⟩, ⟨.and,[3,8]⟩, ⟨.or,[19,18]⟩, ⟨.and,[4,9]⟩, ⟨.or,[21,20]⟩],22⟩

lemma explicit_mono : Monotone2 explicit := by
  intro g hg
  simp only [explicit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem explicit_upper :
    ∃ C : Circuit,
      Monotone2 C ∧ NestedCover.ReadsBack 10 C ∧ C.size ≤ 13 ∧
      Represents (fun i j : Fin 5 => Nat.testBit 18125922 (5*i.val+j.val)) C :=
  ⟨explicit, explicit_mono, by decide +kernel, by decide, by decide +kernel⟩

end MonoConclude64141

end PEqualNP.Outside.L_meta_64141_aux

open PEqualNP.Outside.L_meta_64141_aux
theorem PEqualNP.Outside.L_meta_64141 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18125922 (5 * i.val + j.val)) C) := MonoConclude64141.finish t5_5_18125922.lower
