import Mathlib
import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_78562__k11_aux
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

theorem planBranchOk {T raw k db next v l r}
    (n : Valid T raw k next) (p : poolDBValid T db)
    (check : stepTest db T raw k next v = true)
    (lo : Consistent T raw (k+1) l) (hi : Consistent T raw (k+1) r) :
    Consistent T raw (k+1) (planBranch v l r) :=
  ⟨(level_sound (T:=T) (raw:=raw) (k:=k) (db:=db) (next:=next) (tab:=planBranch v .nil .nil) n p
    (by simpa [planBranch, MapTree.all] using check)).1,lo,hi⟩

end MonoFront64141

namespace MonoFront64141
open MonoSlice64141 MonoDirect64141 MonoAuto64141
theorem balanced_every {α : Type} (key : Nat → α → Nat) (read : Nat → α) (p : α → Prop)
    (ok : ∀ i, p (read i)) (fuel first n : Nat) : (indexedBalanced key read fuel first n).Every p := by
  induction fuel generalizing first n with
  | zero => trivial
  | succ k ih =>
    rw [indexedBalanced]
    split
    · trivial
    · exact ⟨ok _,ih _ _,ih _ _⟩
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
def structPlanChunk (words : Array W) (pairs : PairDecoder) (wb pb ib ow offsets n v : Nat) :
    MapTree PlanNode :=
  indexedBalanced (fun _ x => stateHash x.ws)
    (fun i => structPlanRead words pairs wb pb ib (packDrop (packTake ow (packDrop (ow*i) offsets)) v)) n 0 n
end MonoFront64141

namespace MonoFront64141
open MonoSlice64141 MonoDirect64141 MonoAuto64141
def favorableBank (T : W) (rows : List Nat) : List W → List W → Bool
  | [], [] => true
  | x::xs, y::ys => better T x (projectWord rows y) && favorableBank T rows xs ys
  | _, _ => false
theorem favorableGet {T rows xs ys} (h : favorableBank T rows xs ys=true) (i : Nat) :
    better T (xs.getD i 0) (projectWord rows (ys.getD i 0))=true := by
  induction xs generalizing ys i with
  | nil => cases ys with
    | nil =>
      change better T 0 (projectWord rows 0)=true
      rw [projectWord_zero, better_self]
    | cons y ys => simp [favorableBank] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [favorableBank] at h
    | cons y ys =>
      simp only [favorableBank,Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i
theorem favorablePrefix {T rows xs ys} (h : favorableBank T rows xs ys=true) (g : Prefix) :
    favorableBank T rows (prefixBank xs g) (prefixBank ys g)=true := by
  induction g generalizing xs ys with
  | nil => exact h
  | cons gate tail ih =>
    apply ih
    simp only [favorableBank,Bool.and_eq_true]
    refine ⟨?_,h⟩
    unfold prefixGate
    rw [projectWord_comb]
    apply MonoDirect64141.better_complete
    simp only [obs_word]
    exact toward_comb (better_sound (favorableGet h _)) (better_sound (favorableGet h _)) _
theorem favorablePair {T rows xs ys} (h : favorableBank T rows xs ys=true)
    {x : W × W} (mem : x∈xs.zip ys) : x.1∈xs ∧ better T x.1 (projectWord rows x.2)=true := by
  induction xs generalizing ys with
  | nil => simp at mem
  | cons a xs ih =>
    cases ys with
    | nil => simp at mem
    | cons b ys =>
      simp only [favorableBank,Bool.and_eq_true] at h
      simp only [List.zip_cons_cons,List.mem_cons] at mem
      rcases mem with rfl|mem
      · exact ⟨by simp,h.1⟩
      · obtain ⟨inside,tow⟩ := ih h.2 mem
        exact ⟨List.mem_cons_of_mem _ inside,tow⟩
def favAnchorTest (T : W) (a : Anchor) :=
  a.rows.length == 25 && projectWord a.rows T == a.child && !constWord a.child &&
  projectWord a.rows a.mask == ones && favorableBank a.child a.rows a.roots a.lifts
theorem fav_zip_lift_pass (T : W) (a : Anchor) (n p : Nat) (ha : favAnchorTest T a=true) :
    validDirectPool T (makePool T a n p).item=true := by
  simp only [favAnchorTest,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ha
  obtain ⟨⟨⟨⟨hlen,ht⟩,nc⟩,hm⟩,roots⟩ := ha
  let prog := decodeProg n p
  let parentBank := prefixBank a.lifts prog
  let childBank := prefixBank a.roots prog
  simp only [validDirectPool,validPool,makePool,hlen,ht,nc,hm,beq_self_eq_true,Bool.not_false,
    Bool.and_self,Bool.true_and]
  apply List.all_eq_true.mpr
  intro x hx
  change x ∈ childBank.zip parentBank at hx
  obtain ⟨inside,tow⟩ := favorablePair (favorablePrefix roots prog) hx
  change (numAvail childBank x.1 && better a.child x.1 (projectWord a.rows x.2))=true
  change x.1∈childBank at inside
  simp [numAvail,inside,tow]
def favAnchorsPass (T : W) (anchors : Array Anchor) (ab : Nat) :=
  (List.range (2^ab)).all (fun i => favAnchorTest T (anchors[i]?.getD emptyAnchor))
theorem favReadPass {T anchors ab} (h : favAnchorsPass T anchors ab=true) (v) :
    validDirectPool T (poolRead T anchors ab v).1.item=true := by
  apply fav_zip_lift_pass
  apply List.all_eq_true.mp h
  apply List.mem_range.mpr
  exact Nat.mod_lt _ (by positivity)
theorem fav_packed_db_ok {T anchors ab} (h : favAnchorsPass T anchors ab=true) (first stride n v : Nat) :
    poolDBValid T (poolChunk T anchors ab first stride n v) := by
  unfold poolChunk poolDBValid
  apply balanced_every
  intro i
  exact favReadPass h _
end MonoFront64141

namespace t1_6_7
open MonoFront64141 MonoSlice64141
def raw : List W := [33554379, 33554389, 38]
def target : W := 33554375
def probes : List (Row × Row) := [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 4 :=
  root_lower (L:=3) (test:=brute target raw probes 3) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (brute_valid _ _ _ _)
end t1_6_7

namespace t1_7_11
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [19,33554349,33554382,33554420]
def target : W := 33554311
def a0 : Anchor := ⟨[0,1,2,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33554423,t1_6_7.target,t1_6_7.raw,[19,33554341,33554374],4,t1_6_7.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,3),(0,4),(1,4),(2,3)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 4 1
def ne := planRead words ps 1 4 1
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def j3 := (symJudge acts v2)
theorem chk3 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 2 j3)=true) : Consistent target raw 3 tab := level_sound (T:=target) (raw:=raw) (k:=2) (db:=db0) (tab:=tab) (next:=j3) (symValid (acts:=acts) v2Ok) db0Ok h
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def j4 := (symJudge acts v3)
theorem chk4 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 3 j4)=true) : Consistent target raw 4 tab := level_sound (T:=target) (raw:=raw) (k:=3) (db:=db0) (tab:=tab) (next:=j4) (symValid (acts:=acts) v3Ok) db0Ok h
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def rootNode : PlanNode := ⟨[],ps 0xf,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 5 := root_plan (T:=target) (raw:=raw) (k:=4) (db:=db0) (tab:=v4) (acts:=acts) v4Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_7_11

namespace t1_7_19
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [50,33554325,33554345,78]
def target : W := 33554319
def a0 : Anchor := ⟨[0,2,3,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33554429,t1_6_7.target,t1_6_7.raw,[33554325,33554345,76],4,t1_6_7.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,4),(0,5),(1,4),(1,6)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 4 1
def ne := planRead words ps 1 4 1
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def j3 := (symJudge acts v2)
theorem chk3 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 2 j3)=true) : Consistent target raw 3 tab := level_sound (T:=target) (raw:=raw) (k:=2) (db:=db0) (tab:=tab) (next:=j3) (symValid (acts:=acts) v2Ok) db0Ok h
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def j4 := (symJudge acts v3)
theorem chk4 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 3 j4)=true) : Consistent target raw 4 tab := level_sound (T:=target) (raw:=raw) (k:=3) (db:=db0) (tab:=tab) (next:=j4) (symValid (acts:=acts) v3Ok) db0Ok h
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def rootNode : PlanNode := ⟨[],ps 0xf,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 5 := root_plan (T:=target) (raw:=raw) (k:=4) (db:=db0) (tab:=v4) (acts:=acts) v4Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_7_19

namespace t1_7_26
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33554331,33554349,33554382,119]
def target : W := 7
def a0 : Anchor := ⟨[0,1,2,4,5,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],119,t1_6_7.target,t1_6_7.raw,[19,37,70],4,t1_6_7.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,3),(0,4),(0,5),(1,4)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 4 1
def ne := planRead words ps 1 4 1
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def j3 := (symJudge acts v2)
theorem chk3 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 2 j3)=true) : Consistent target raw 3 tab := level_sound (T:=target) (raw:=raw) (k:=2) (db:=db0) (tab:=tab) (next:=j3) (symValid (acts:=acts) v2Ok) db0Ok h
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def j4 := (symJudge acts v3)
theorem chk4 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 3 j4)=true) : Consistent target raw 4 tab := level_sound (T:=target) (raw:=raw) (k:=3) (db:=db0) (tab:=tab) (next:=j4) (symValid (acts:=acts) v3Ok) db0Ok h
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def rootNode : PlanNode := ⟨[],ps 0xf,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 5 := root_plan (T:=target) (raw:=raw) (k:=4) (db:=db0) (tab:=v4) (acts:=acts) v4Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_7_26

namespace t1_8_13
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33554219,33554261,158,230]
def target : W := 33554183
def a0 : Anchor := ⟨[0,1,2,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33554407,t1_6_7.target,t1_6_7.raw,[33554211,33554245,134],4,t1_6_7.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,3),(0,4),(1,3),(1,5)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 4 1
def ne := planRead words ps 1 4 1
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def j3 := (symJudge acts v2)
theorem chk3 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 2 j3)=true) : Consistent target raw 3 tab := level_sound (T:=target) (raw:=raw) (k:=2) (db:=db0) (tab:=tab) (next:=j3) (symValid (acts:=acts) v2Ok) db0Ok h
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def j4 := (symJudge acts v3)
theorem chk4 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 3 j4)=true) : Consistent target raw 4 tab := level_sound (T:=target) (raw:=raw) (k:=3) (db:=db0) (tab:=tab) (next:=j4) (symValid (acts:=acts) v3Ok) db0Ok h
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def rootNode : PlanNode := ⟨[],ps 0xf,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 5 := root_plan (T:=target) (raw:=raw) (k:=4) (db:=db0) (tab:=v4) (acts:=acts) v4Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_8_13

namespace t1_8_17
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [37,42,33554259,33554332]
def target : W := 33554207
def a0 : Anchor := ⟨[0,2,4,5,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33554421,t1_6_7.target,t1_6_7.raw,[37,33554257,33554324],4,t1_6_7.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,5),(0,6),(1,6),(2,5)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 4 1
def ne := planRead words ps 1 4 1
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def j3 := (symJudge acts v2)
theorem chk3 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 2 j3)=true) : Consistent target raw 3 tab := level_sound (T:=target) (raw:=raw) (k:=2) (db:=db0) (tab:=tab) (next:=j3) (symValid (acts:=acts) v2Ok) db0Ok h
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def j4 := (symJudge acts v3)
theorem chk4 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 3 j4)=true) : Consistent target raw 4 tab := level_sound (T:=target) (raw:=raw) (k:=3) (db:=db0) (tab:=tab) (next:=j4) (symValid (acts:=acts) v3Ok) db0Ok h
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def rootNode : PlanNode := ⟨[],ps 0xf,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 5 := root_plan (T:=target) (raw:=raw) (k:=4) (db:=db0) (tab:=v4) (acts:=acts) v4Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_8_17

namespace t1_8_24
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [147,33554303,33554349,33554382,33554420]
def target : W := 33554183
def a0 : Anchor := ⟨[0,1,2,7,4,5,6,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],33554423,t1_7_26.target,t1_7_26.raw,[147,33554341,33554374,33554295],5,t1_7_26.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,3),(0,4),(0,7),(1,4),(2,3)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 5 1
def ne := planRead words ps 1 5 1
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def j3 := (symJudge acts v2)
theorem chk3 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 2 j3)=true) : Consistent target raw 3 tab := level_sound (T:=target) (raw:=raw) (k:=2) (db:=db0) (tab:=tab) (next:=j3) (symValid (acts:=acts) v2Ok) db0Ok h
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def j4 := (symJudge acts v3)
theorem chk4 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 3 j4)=true) : Consistent target raw 4 tab := level_sound (T:=target) (raw:=raw) (k:=3) (db:=db0) (tab:=tab) (next:=j4) (symValid (acts:=acts) v3Ok) db0Ok h
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def j5 := (symJudge acts v4)
theorem chk5 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 4 j5)=true) : Consistent target raw 5 tab := level_sound (T:=target) (raw:=raw) (k:=4) (db:=db0) (tab:=tab) (next:=j5) (symValid (acts:=acts) v4Ok) db0Ok h
def v5 : MapTree PlanNode := .nil
theorem v5Ok : Consistent target raw 5 v5 := trivial
def rootNode : PlanNode := ⟨[],ps 0x1f,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 6 := root_plan (T:=target) (raw:=raw) (k:=5) (db:=db0) (tab:=v5) (acts:=acts) v5Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_8_24

namespace t1_8_25
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [161,100,42,33554259,33554332]
def target : W := 33554207
def a0 : Anchor := ⟨[3,0,1,4,5,7,6,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],33554427,t1_7_19.target,t1_7_19.raw,[161,42,33554328,33554259],5,t1_7_19.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,5),(0,6),(1,6),(2,5),(2,7)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 5 1
def ne := planRead words ps 1 5 1
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def j3 := (symJudge acts v2)
theorem chk3 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 2 j3)=true) : Consistent target raw 3 tab := level_sound (T:=target) (raw:=raw) (k:=2) (db:=db0) (tab:=tab) (next:=j3) (symValid (acts:=acts) v2Ok) db0Ok h
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def j4 := (symJudge acts v3)
theorem chk4 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 3 j4)=true) : Consistent target raw 4 tab := level_sound (T:=target) (raw:=raw) (k:=3) (db:=db0) (tab:=tab) (next:=j4) (symValid (acts:=acts) v3Ok) db0Ok h
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def j5 := (symJudge acts v4)
theorem chk5 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 4 j5)=true) : Consistent target raw 5 tab := level_sound (T:=target) (raw:=raw) (k:=4) (db:=db0) (tab:=tab) (next:=j5) (symValid (acts:=acts) v4Ok) db0Ok h
def v5 : MapTree PlanNode := .nil
theorem v5Ok : Consistent target raw 5 v5 := trivial
def rootNode : PlanNode := ⟨[],ps 0x1f,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 6 := root_plan (T:=target) (raw:=raw) (k:=5) (db:=db0) (tab:=v5) (acts:=acts) v5Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_8_25

namespace t1_9_10
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33554179,33553997,182,312,464]
def target : W := 33553951
def a0 : Anchor := ⟨[2,3,4,5,6,7,8,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],508,t1_7_11.target,t1_7_11.raw,[76,180,312,464],5,t1_7_11.lower⟩
def a1 : Anchor := ⟨[0,1,2,8,6,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33554279,t1_6_7.target,t1_6_7.raw,[33554179,33553989,38],4,t1_6_7.lower⟩
def a2 : Anchor := ⟨[1,3,0,2,8,5,6,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],33554287,t1_7_19.target,t1_7_19.raw,[296,33554179,38,33553997],5,t1_7_19.lower⟩
def a3 : Anchor := ⟨[0,3,1,4,2,8,6,7,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],33554399,t1_8_17.target,t1_8_17.raw,[33554179,280,33553997,150],5,t1_8_17.lower⟩
def anchors : Array Anchor := #[a0,a1,a2,a3]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 2=true := by decide +kernel
def pd := poolChunk target anchors 2
def pe := poolRead target anchors 2
def db0 := pd 0 5 4 0x18820
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 5 4 _
def pairsData : List (Row × Row) := [(0,5),(0,6),(0,8),(1,5),(1,8),(2,5),(2,6),(3,6),(4,5),(4,7)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[4,182,312,464,33553997,33554175,33554179]
def nd := structPlanChunk words ps 3 10 10
def ne := structPlanRead words ps 3 10 10
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def j5 := hybridNode acts v4 db0 4
theorem chk5 {tab : MapTree PlanNode} (h : tab.all j5=true) : Consistent target raw 5 tab := hybridLevel (T:=target) (raw:=raw) (k:=4) (db:=db0) (acts:=acts) (prev:=v4) (tab:=tab) v4Ok db0Ok h
def v5b0 := nd 6 0xfc0 2 0xc5208e3202d6a631901194030dac606
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b0Ok : Consistent target raw 5 v5b0 := chk5 (tab:=v5b0) (by decide +kernel)
def j6 := hybridNode acts v5b0 db0 5
theorem chk6 {tab : MapTree PlanNode} (h : tab.all j6=true) : Consistent target raw 6 tab := hybridLevel (T:=target) (raw:=raw) (k:=5) (db:=db0) (acts:=acts) (prev:=v5b0) (tab:=tab) v5b0Ok db0Ok h
def v6b0 := nd 1 0x0 1 0x283a06809c4953354b74a01412fe358c5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b0Ok : Consistent target raw 6 v6b0 := chk6 (tab:=v6b0) (by decide +kernel)
def rootNode : PlanNode := ⟨[],ps 0x197,codes 10 0 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 7 := root_plan (T:=target) (raw:=raw) (k:=6) (db:=db0) (tab:=v6b0) (acts:=acts) v6b0Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_9_10

namespace t1_10_8
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33553483,149,294,568]
def target : W := 63
def a0 : Anchor := ⟨[1,3,5,6,8,9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],33554282,t1_6_7.target,t1_6_7.raw,[33553482,290,552],4,t1_6_7.lower⟩
def a1 : Anchor := ⟨[0,1,2,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33553863,t1_6_7.target,t1_6_7.raw,[33553475,133,262],4,t1_6_7.lower⟩
def a2 : Anchor := ⟨[0,3,4,6,7,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33554137,t1_6_7.target,t1_6_7.raw,[33553481,145,536],4,t1_6_7.lower⟩
def a3 : Anchor := ⟨[2,4,5,7,8,9,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],948,t1_6_7.target,t1_6_7.raw,[148,292,560],4,t1_6_7.lower⟩
def anchors : Array Anchor := #[a0,a1,a2,a3]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 2=true := by decide +kernel
def pd := poolChunk target anchors 2
def pe := poolRead target anchors 2
def db0 := pd 0 5 4 0x18820
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 5 4 _
def pairsData : List (Row × Row) := [(0,6),(0,7),(1,6),(1,8),(1,9),(2,7),(2,8),(2,9),(3,6),(3,9),(4,7),(4,9),(5,8),(5,9)]
def ps := decodePairs pairsData
def action0 : Action target raw := ⟨[0,3,4,1,2,5,6,7,9,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],[⟨6,false,2⟩,⟨256,false,1⟩,⟨33553633,true,0⟩,⟨512,true,1⟩,⟨24,true,2⟩],by decide +kernel,by decide +kernel⟩
def action1 : Action target raw := ⟨[1,0,2,3,5,4,6,8,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],[⟨145,false,1⟩,⟨33553996,true,0⟩,⟨290,true,1⟩],by decide +kernel,by decide +kernel⟩
def action2 : Action target raw := ⟨[3,0,4,1,5,2,6,9,7,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],[⟨1,false,3⟩,⟨132,false,2⟩,⟨16,false,1⟩,⟨33553472,true,0⟩,⟨770,true,1⟩,⟨8,true,2⟩,⟨32,true,3⟩],by decide +kernel,by decide +kernel⟩
def action3 : Action target raw := ⟨[1,3,5,0,2,4,6,8,9,7,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],[⟨4,false,3⟩,⟨2,false,2⟩,⟨385,false,1⟩,⟨33553472,true,0⟩,⟨32,true,1⟩,⟨528,true,2⟩,⟨8,true,3⟩],by decide +kernel,by decide +kernel⟩
def action4 : Action target raw := ⟨[3,1,5,0,4,2,6,9,8,7,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],[⟨5,false,3⟩,⟨128,false,2⟩,⟨33553746,true,0⟩,⟨512,true,2⟩,⟨40,true,3⟩],by decide +kernel,by decide +kernel⟩
def acts : List (Action target raw) := [action0,action1,action2,action3,action4]
def words : Array W := #[149,294,439,568,701,830,33553483,33553631,33553775,33554043]
def nd := structPlanChunk words ps 4 14 10
def ne := structPlanRead words ps 4 14 10
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def j3 := hybridNode acts v2 db0 2
theorem chk3 {tab : MapTree PlanNode} (h : tab.all j3=true) : Consistent target raw 3 tab := hybridLevel (T:=target) (raw:=raw) (k:=2) (db:=db0) (acts:=acts) (prev:=v2) (tab:=tab) v2Ok db0Ok h
def v3b0 := nd 7 0x2700 2 0xa0a811400c402e96601282a045003101d454264
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v3b0Ok : Consistent target raw 3 v3b0 := chk3 (tab:=v3b0) (by decide +kernel)
def j4 := hybridNode acts v3b0 db0 3
theorem chk4 {tab : MapTree PlanNode} (h : tab.all j4=true) : Consistent target raw 4 tab := hybridLevel (T:=target) (raw:=raw) (k:=3) (db:=db0) (acts:=acts) (prev:=v3b0) (tab:=tab) v3b0Ok db0Ok h
def v4b0 := nd 8 0xc06000 3 0xa02839cc7900720e48491065a0a809d07900722a1e381705a0a809c47900723814541065
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v4b0Ok : Consistent target raw 4 v4b0 := chk4 (tab:=v4b0) (by decide +kernel)
def j5 := hybridNode acts v4b0 db0 4
theorem chk5 {tab : MapTree PlanNode} (h : tab.all j5=true) : Consistent target raw 5 tab := hybridLevel (T:=target) (raw:=raw) (k:=4) (db:=db0) (acts:=acts) (prev:=v4b0) (tab:=tab) v4b0Ok db0Ok h
def v5b0 := nd 8 0xcd00 2 0x503414ed3ace538d007bb58d10004260000000004000001d49c62e0cb4150341ce53a9664491a202030010000000000000aed4321065
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b0Ok : Consistent target raw 5 v5b0 := chk5 (tab:=v5b0) (by decide +kernel)
def j6 := hybridNode acts v5b0 db0 5
theorem chk6 {tab : MapTree PlanNode} (h : tab.all j6=true) : Consistent target raw 6 tab := hybridLevel (T:=target) (raw:=raw) (k:=5) (db:=db0) (acts:=acts) (prev:=v5b0) (tab:=tab) v5b0Ok db0Ok h
def v6b0 := nd 1 0x0 1 0x274a0675a0a71a00daa08b1a202337ede31064
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b0Ok : Consistent target raw 6 v6b0 := chk6 (tab:=v6b0) (by decide +kernel)
def rootNode : PlanNode := ⟨[],ps 0x107,codes 10 0 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 7 := root_plan (T:=target) (raw:=raw) (k:=6) (db:=db0) (tab:=v6b0) (acts:=acts) v6b0Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_10_8

namespace t1_10_12
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33553579,33553989,342,632,924]
def target : W := 33553439
def a0 : Anchor := ⟨[1,3,4,5,6,7,8,9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],1018,t1_8_13.target,t1_8_13.raw,[170,338,632,920],5,t1_8_13.lower⟩
def a1 : Anchor := ⟨[4,0,1,3,6,9,5,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],33554043,t1_7_19.target,t1_7_19.raw,[33553985,82,536,33553451],5,t1_7_19.lower⟩
def a2 : Anchor := ⟨[0,1,2,6,7,9,8,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],33554375,t1_7_11.target,t1_7_11.raw,[33553539,33553989,326,900],5,t1_7_11.lower⟩
def a3 : Anchor := ⟨[0,3,2,4,1,9,7,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],33554335,t1_8_17.target,t1_8_17.raw,[33553925,536,33553547,278],5,t1_8_17.lower⟩
def anchors : Array Anchor := #[a0,a1,a2,a3]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 2=true := by decide +kernel
def pd := poolChunk target anchors 2
def pe := poolRead target anchors 2
def db0 := pd 0 5 4 0x18820
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 5 4 _
def pairsData : List (Row × Row) := [(0,5),(0,6),(0,7),(0,9),(1,5),(1,6),(1,7),(2,6),(2,8),(2,9),(3,5),(3,7),(4,8)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[2,342,632,924,33553579,33553919,33553989]
def nd := structPlanChunk words ps 3 13 10
def ne := structPlanRead words ps 3 13 10
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def j5 := hybridNode acts v4 db0 4
theorem chk5 {tab : MapTree PlanNode} (h : tab.all j5=true) : Consistent target raw 5 tab := hybridLevel (T:=target) (raw:=raw) (k:=4) (db:=db0) (acts:=acts) (prev:=v4) (tab:=tab) v4Ok db0Ok h
def v5b0 := nd 6 0xfc0 2 0xe610500182d6a631903014451dac606
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b0Ok : Consistent target raw 5 v5b0 := chk5 (tab:=v5b0) (by decide +kernel)
def j6 := hybridNode acts v5b0 db0 5
theorem chk6 {tab : MapTree PlanNode} (h : tab.all j6=true) : Consistent target raw 6 tab := hybridLevel (T:=target) (raw:=raw) (k:=5) (db:=db0) (acts:=acts) (prev:=v5b0) (tab:=tab) v5b0Ok db0Ok h
def v6b0 := nd 1 0x0 1 0x141d03404e24beafa6fa900a09fff358c5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b0Ok : Consistent target raw 6 v6b0 := chk6 (tab:=v6b0) (by decide +kernel)
def rootNode : PlanNode := ⟨[],ps 0x893,codes 10 0 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 7 := root_plan (T:=target) (raw:=raw) (k:=6) (db:=db0) (tab:=v6b0) (acts:=acts) v6b0Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_10_12

namespace t1_10_21
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33553591,33553755,33554029,910]
def target : W := 33553423
def a0 : Anchor := ⟨[1,2,3,7,8,9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],910,t1_6_7.target,t1_6_7.raw,[134,266,524],4,t1_6_7.lower⟩
def a1 : Anchor := ⟨[0,2,3,5,6,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33554029,t1_6_7.target,t1_6_7.raw,[33553445,33553481,524],4,t1_6_7.lower⟩
def a2 : Anchor := ⟨[0,1,3,4,6,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33553755,t1_6_7.target,t1_6_7.raw,[33553427,33553481,266],4,t1_6_7.lower⟩
def a3 : Anchor := ⟨[0,1,2,4,5,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33553591,t1_6_7.target,t1_6_7.raw,[33553427,33553445,134],4,t1_6_7.lower⟩
def anchors : Array Anchor := #[a0,a1,a2,a3]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 2=true := by decide +kernel
def pd := poolChunk target anchors 2
def pe := poolRead target anchors 2
def db0 := pd 0 5 4 0x18820
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 5 4 _
def pairsData : List (Row × Row) := [(0,4),(0,5),(0,6),(1,4),(1,7),(1,8),(2,5),(2,7),(2,9),(3,5),(3,6),(3,8),(3,9)]
def ps := decodePairs pairsData
def action0 : Action target raw := ⟨[0,2,1,3,5,4,6,7,9,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],[⟨274,false,1⟩,⟨33553609,true,0⟩,⟨548,true,1⟩],by decide +kernel,by decide +kernel⟩
def action1 : Action target raw := ⟨[0,1,3,2,4,6,5,8,7,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],[⟨164,false,1⟩,⟨33553939,true,0⟩,⟨328,true,1⟩],by decide +kernel,by decide +kernel⟩
def action2 : Action target raw := ⟨[0,2,3,1,5,6,4,9,7,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],[⟨128,false,2⟩,⟨54,false,1⟩,⟨33553409,true,0⟩,⟨768,true,1⟩,⟨72,true,2⟩],by decide +kernel,by decide +kernel⟩
def action3 : Action target raw := ⟨[0,3,1,2,6,4,5,8,9,7,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],[⟨18,false,2⟩,⟨384,false,1⟩,⟨33553409,true,0⟩,⟨108,true,1⟩,⟨512,true,2⟩],by decide +kernel,by decide +kernel⟩
def action4 : Action target raw := ⟨[0,3,2,1,6,5,4,9,8,7,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],[⟨146,false,2⟩,⟨33553701,true,0⟩,⟨584,true,2⟩],by decide +kernel,by decide +kernel⟩
def acts : List (Action target raw) := [action0,action1,action2,action3,action4]
def words : Array W := #[134,266,910,33553427,33553445,33553481,33553591,33553755,33554029]
def nd := structPlanChunk words ps 4 13 10
def ne := structPlanRead words ps 4 13 10
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def j3 := hybridNode acts v2 db0 2
theorem chk3 {tab : MapTree PlanNode} (h : tab.all j3=true) : Consistent target raw 3 tab := hybridLevel (T:=target) (raw:=raw) (k:=2) (db:=db0) (acts:=acts) (prev:=v2) (tab:=tab) v2Ok db0Ok h
def v3b0 := nd 7 0x2680 2 0x282a045003113604a8694150028018858681034
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v3b0Ok : Consistent target raw 3 v3b0 := chk3 (tab:=v3b0) (by decide +kernel)
def j4 := hybridNode acts v3b0 db0 3
theorem chk4 {tab : MapTree PlanNode} (h : tab.all j4=true) : Consistent target raw 4 tab := hybridLevel (T:=target) (raw:=raw) (k:=3) (db:=db0) (acts:=acts) (prev:=v3b0) (tab:=tab) v3b0Ok db0Ok h
def v4b0 := nd 8 0xc06000 3 0x9c682a0472004112d02874359c683a08720041198e8716059c682a007200410b0a287035
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v4b0Ok : Consistent target raw 4 v4b0 := chk4 (tab:=v4b0) (by decide +kernel)
def j5 := hybridNode acts v4b0 db0 4
theorem chk5 {tab : MapTree PlanNode} (h : tab.all j5=true) : Consistent target raw 5 tab := hybridLevel (T:=target) (raw:=raw) (k:=4) (db:=db0) (acts:=acts) (prev:=v4b0) (tab:=tab) v4b0Ok db0Ok h
def v5b0 := nd 8 0xcc00 2 0x139ce341503401646d2409010980000000000800007b92287635a02729c682a04ba92340901018000000000000040792e287605
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b0Ok : Consistent target raw 5 v5b0 := chk5 (tab:=v5b0) (by decide +kernel)
def j6 := hybridNode acts v5b0 db0 5
theorem chk6 {tab : MapTree PlanNode} (h : tab.all j6=true) : Consistent target raw 6 tab := hybridLevel (T:=target) (raw:=raw) (k:=5) (db:=db0) (acts:=acts) (prev:=v5b0) (tab:=tab) v5b0Ok db0Ok h
def v6b0 := nd 1 0x0 1 0x13ad0140ce9414e26d1a6c0d10119bbfe28764
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b0Ok : Consistent target raw 6 v6b0 := chk6 (tab:=v6b0) (by decide +kernel)
def rootNode : PlanNode := ⟨[],ps 0xf,codes 10 0 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 7 := root_plan (T:=target) (raw:=raw) (k:=6) (db:=db0) (tab:=v6b0) (acts:=acts) v6b0Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_10_21

namespace t1_11_9
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33552523,33552661,614,1144,1952]
def target : W := 33552447
def a0 : Anchor := ⟨[0,1,2,3,4,5,7,8,9,10,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],33554367,t1_10_8.target,t1_10_8.raw,[33552523,33552661,550,1080],7,t1_10_8.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,6),(0,7),(0,8),(1,7),(3,7),(5,6)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 6 1
def ne := planRead words ps 1 6 1
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def j3 := (symJudge acts v2)
theorem chk3 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 2 j3)=true) : Consistent target raw 3 tab := level_sound (T:=target) (raw:=raw) (k:=2) (db:=db0) (tab:=tab) (next:=j3) (symValid (acts:=acts) v2Ok) db0Ok h
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def j4 := (symJudge acts v3)
theorem chk4 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 3 j4)=true) : Consistent target raw 4 tab := level_sound (T:=target) (raw:=raw) (k:=3) (db:=db0) (tab:=tab) (next:=j4) (symValid (acts:=acts) v3Ok) db0Ok h
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def j5 := (symJudge acts v4)
theorem chk5 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 4 j5)=true) : Consistent target raw 5 tab := level_sound (T:=target) (raw:=raw) (k:=4) (db:=db0) (tab:=tab) (next:=j5) (symValid (acts:=acts) v4Ok) db0Ok h
def v5 : MapTree PlanNode := .nil
theorem v5Ok : Consistent target raw 5 v5 := trivial
def j6 := (symJudge acts v5)
theorem chk6 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 5 j6)=true) : Consistent target raw 6 tab := level_sound (T:=target) (raw:=raw) (k:=5) (db:=db0) (tab:=tab) (next:=j6) (symValid (acts:=acts) v5Ok) db0Ok h
def v6 : MapTree PlanNode := .nil
theorem v6Ok : Consistent target raw 6 v6 := trivial
def j7 := (symJudge acts v6)
theorem chk7 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 6 j7)=true) : Consistent target raw 7 tab := level_sound (T:=target) (raw:=raw) (k:=6) (db:=db0) (tab:=tab) (next:=j7) (symValid (acts:=acts) v6Ok) db0Ok h
theorem br7 {v l r} (h : stepTest db0 target raw 6 j7 v=true) (hl : Consistent target raw 7 l) (hr : Consistent target raw 7 r) : Consistent target raw 7 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=6) (db:=db0) (next:=j7) (symValid (acts:=acts) v6Ok) db0Ok h hl hr
def v7 : MapTree PlanNode := .nil
theorem v7Ok : Consistent target raw 7 v7 := trivial
def rootNode : PlanNode := ⟨[],ps 0x3f,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 8 := root_plan (T:=target) (raw:=raw) (k:=7) (db:=db0) (tab:=v7) (acts:=acts) v7Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_11_9

namespace t1_11_23
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33552727,33553131,33553597,1850,1996]
def target : W := 33552399
def a0 : Anchor := ⟨[0,1,3,5,6,7,9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],33553131,t1_7_11.target,t1_7_11.raw,[33552451,33552553,554,712],5,t1_7_11.lower⟩
def a1 : Anchor := ⟨[0,2,3,7,4,5,10,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],33553597,t1_7_11.target,t1_7_11.raw,[33552405,33552553,1164,1080],5,t1_7_11.lower⟩
def a2 : Anchor := ⟨[1,2,3,4,5,8,9,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],1854,t1_8_13.target,t1_8_13.raw,[278,554,1084,1804],5,t1_8_13.lower⟩
def a3 : Anchor := ⟨[2,1,3,6,7,8,10,9,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],1998,t1_8_13.target,t1_8_13.raw,[326,1164,714,1802],5,t1_8_13.lower⟩
def anchors : Array Anchor := #[a0,a1,a2,a3]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 2=true := by decide +kernel
def pd := poolChunk target anchors 2
def pe := poolRead target anchors 2
def db0 := pd 0 5 4 0x18820
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 5 4 _
def pairsData : List (Row × Row) := [(0,4),(0,5),(0,6),(0,7),(1,4),(1,5),(1,6),(1,8),(2,4),(2,6),(2,7),(2,8),(3,5),(3,7),(3,9),(3,10)]
def ps := decodePairs pairsData
def action0 : Action target raw := ⟨[0,2,1,3,6,7,4,5,8,10,9,11,12,13,14,15,16,17,18,19,20,21,22,23,24],[⟨48,false,2⟩,⟨514,false,1⟩,⟨33552649,true,0⟩,⟨1028,true,1⟩,⟨192,true,2⟩],by decide +kernel,by decide +kernel⟩
def acts : List (Action target raw) := [action0]
def words : Array W := #[1850,1996,33552727,33553131,33553597]
def nd := structPlanChunk words ps 3 16 10
def ne := structPlanRead words ps 3 16 10
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def v5 : MapTree PlanNode := .nil
theorem v5Ok : Consistent target raw 5 v5 := trivial
def j6 := hybridNode acts v5 db0 5
theorem chk6 {tab : MapTree PlanNode} (h : tab.all j6=true) : Consistent target raw 6 tab := hybridLevel (T:=target) (raw:=raw) (k:=5) (db:=db0) (acts:=acts) (prev:=v5) (tab:=tab) v5Ok db0Ok h
def v6b0 := nd 1 0x0 1 0x283a0a81a0092a80064a804c4ffff111a5
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b0Ok : Consistent target raw 6 v6b0 := chk6 (tab:=v6b0) (by decide +kernel)
def rootNode : PlanNode := ⟨[],ps 0x147,codes 10 0 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 7 := root_plan (T:=target) (raw:=raw) (k:=6) (db:=db0) (tab:=v6b0) (acts:=acts) v6b0Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_11_23

namespace t1_11_29
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33553380,363,691,33553629,33554206]
def target : W := 33552415
def a0 : Anchor := ⟨[0,1,3,4,5,6,7,8,9,10,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],2043,t1_10_21.target,t1_10_21.raw,[363,691,1241,1818],7,t1_10_21.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,5),(0,6),(0,7),(1,5),(2,10)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 5 1
def ne := planRead words ps 1 5 1
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def j3 := (symJudge acts v2)
theorem chk3 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 2 j3)=true) : Consistent target raw 3 tab := level_sound (T:=target) (raw:=raw) (k:=2) (db:=db0) (tab:=tab) (next:=j3) (symValid (acts:=acts) v2Ok) db0Ok h
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def j4 := (symJudge acts v3)
theorem chk4 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 3 j4)=true) : Consistent target raw 4 tab := level_sound (T:=target) (raw:=raw) (k:=3) (db:=db0) (tab:=tab) (next:=j4) (symValid (acts:=acts) v3Ok) db0Ok h
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def j5 := (symJudge acts v4)
theorem chk5 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 4 j5)=true) : Consistent target raw 5 tab := level_sound (T:=target) (raw:=raw) (k:=4) (db:=db0) (tab:=tab) (next:=j5) (symValid (acts:=acts) v4Ok) db0Ok h
def v5 : MapTree PlanNode := .nil
theorem v5Ok : Consistent target raw 5 v5 := trivial
def j6 := (symJudge acts v5)
theorem chk6 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 5 j6)=true) : Consistent target raw 6 tab := level_sound (T:=target) (raw:=raw) (k:=5) (db:=db0) (tab:=tab) (next:=j6) (symValid (acts:=acts) v5Ok) db0Ok h
def v6 : MapTree PlanNode := .nil
theorem v6Ok : Consistent target raw 6 v6 := trivial
def j7 := (symJudge acts v6)
theorem chk7 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 6 j7)=true) : Consistent target raw 7 tab := level_sound (T:=target) (raw:=raw) (k:=6) (db:=db0) (tab:=tab) (next:=j7) (symValid (acts:=acts) v6Ok) db0Ok h
theorem br7 {v l r} (h : stepTest db0 target raw 6 j7 v=true) (hl : Consistent target raw 7 l) (hr : Consistent target raw 7 r) : Consistent target raw 7 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=6) (db:=db0) (next:=j7) (symValid (acts:=acts) v6Ok) db0Ok h hl hr
def v7 : MapTree PlanNode := .nil
theorem v7Ok : Consistent target raw 7 v7 := trivial
def rootNode : PlanNode := ⟨[],ps 0x1f,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 8 := root_plan (T:=target) (raw:=raw) (k:=7) (db:=db0) (tab:=v7) (acts:=acts) v7Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_11_29

namespace t1_12_15
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33550667,33550997,1254,2296,3902]
def target : W := 33550399
def a0 : Anchor := ⟨[0,1,2,3,4,5,8,9,10,11,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8],33554239,t1_10_8.target,t1_10_8.raw,[33550603,33550869,1062,2104],7,t1_10_8.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,6),(0,7),(1,6),(1,8),(3,8)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 5 1
def ne := planRead words ps 1 5 1
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def j3 := (symJudge acts v2)
theorem chk3 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 2 j3)=true) : Consistent target raw 3 tab := level_sound (T:=target) (raw:=raw) (k:=2) (db:=db0) (tab:=tab) (next:=j3) (symValid (acts:=acts) v2Ok) db0Ok h
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def j4 := (symJudge acts v3)
theorem chk4 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 3 j4)=true) : Consistent target raw 4 tab := level_sound (T:=target) (raw:=raw) (k:=3) (db:=db0) (tab:=tab) (next:=j4) (symValid (acts:=acts) v3Ok) db0Ok h
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def j5 := (symJudge acts v4)
theorem chk5 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 4 j5)=true) : Consistent target raw 5 tab := level_sound (T:=target) (raw:=raw) (k:=4) (db:=db0) (tab:=tab) (next:=j5) (symValid (acts:=acts) v4Ok) db0Ok h
def v5 : MapTree PlanNode := .nil
theorem v5Ok : Consistent target raw 5 v5 := trivial
def j6 := (symJudge acts v5)
theorem chk6 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 5 j6)=true) : Consistent target raw 6 tab := level_sound (T:=target) (raw:=raw) (k:=5) (db:=db0) (tab:=tab) (next:=j6) (symValid (acts:=acts) v5Ok) db0Ok h
def v6 : MapTree PlanNode := .nil
theorem v6Ok : Consistent target raw 6 v6 := trivial
def j7 := (symJudge acts v6)
theorem chk7 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 6 j7)=true) : Consistent target raw 7 tab := level_sound (T:=target) (raw:=raw) (k:=6) (db:=db0) (tab:=tab) (next:=j7) (symValid (acts:=acts) v6Ok) db0Ok h
theorem br7 {v l r} (h : stepTest db0 target raw 6 j7 v=true) (hl : Consistent target raw 7 l) (hr : Consistent target raw 7 r) : Consistent target raw 7 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=6) (db:=db0) (next:=j7) (symValid (acts:=acts) v6Ok) db0Ok h hl hr
def v7 : MapTree PlanNode := .nil
theorem v7Ok : Consistent target raw 7 v7 := trivial
def rootNode : PlanNode := ⟨[],ps 0x1f,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 8 := root_plan (T:=target) (raw:=raw) (k:=7) (db:=db0) (tab:=v7) (acts:=acts) v7Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_12_15

namespace t1_12_28
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [970,33551061,33551719,33552825,3646]
def target : W := 33550399
def a0 : Anchor := ⟨[0,2,4,5,6,7,8,9,10,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33554421,t1_10_21.target,t1_10_21.raw,[33551061,33551717,33552817,3636],7,t1_10_21.lower⟩
def anchors : Array Anchor := #[a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 1=true := by decide +kernel
def pd := poolChunk target anchors 1
def pe := poolRead target anchors 1
def db0 := pd 0 4 1 0x0
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 4 1 _
def pairsData : List (Row × Row) := [(0,6),(0,7),(0,8),(1,6),(1,10)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[]
def nd := planChunk words ps 1 5 1
def ne := planRead words ps 1 5 1
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def j3 := (symJudge acts v2)
theorem chk3 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 2 j3)=true) : Consistent target raw 3 tab := level_sound (T:=target) (raw:=raw) (k:=2) (db:=db0) (tab:=tab) (next:=j3) (symValid (acts:=acts) v2Ok) db0Ok h
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def j4 := (symJudge acts v3)
theorem chk4 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 3 j4)=true) : Consistent target raw 4 tab := level_sound (T:=target) (raw:=raw) (k:=3) (db:=db0) (tab:=tab) (next:=j4) (symValid (acts:=acts) v3Ok) db0Ok h
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def j5 := (symJudge acts v4)
theorem chk5 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 4 j5)=true) : Consistent target raw 5 tab := level_sound (T:=target) (raw:=raw) (k:=4) (db:=db0) (tab:=tab) (next:=j5) (symValid (acts:=acts) v4Ok) db0Ok h
def v5 : MapTree PlanNode := .nil
theorem v5Ok : Consistent target raw 5 v5 := trivial
def j6 := (symJudge acts v5)
theorem chk6 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 5 j6)=true) : Consistent target raw 6 tab := level_sound (T:=target) (raw:=raw) (k:=5) (db:=db0) (tab:=tab) (next:=j6) (symValid (acts:=acts) v5Ok) db0Ok h
def v6 : MapTree PlanNode := .nil
theorem v6Ok : Consistent target raw 6 v6 := trivial
def j7 := (symJudge acts v6)
theorem chk7 {tab : MapTree PlanNode} (h : tab.all (stepTest db0 target raw 6 j7)=true) : Consistent target raw 7 tab := level_sound (T:=target) (raw:=raw) (k:=6) (db:=db0) (tab:=tab) (next:=j7) (symValid (acts:=acts) v6Ok) db0Ok h
theorem br7 {v l r} (h : stepTest db0 target raw 6 j7 v=true) (hl : Consistent target raw 7 l) (hr : Consistent target raw 7 r) : Consistent target raw 7 (planBranch v l r) := planBranchOk (T:=target) (raw:=raw) (k:=6) (db:=db0) (next:=j7) (symValid (acts:=acts) v6Ok) db0Ok h hl hr
def v7 : MapTree PlanNode := .nil
theorem v7Ok : Consistent target raw 7 v7 := trivial
def rootNode : PlanNode := ⟨[],ps 0x1f,codes 1 1 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 8 := root_plan (T:=target) (raw:=raw) (k:=7) (db:=db0) (tab:=v7) (acts:=acts) v7Ok db0Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_12_28

namespace t1_16_22
open MonoFront64141 MonoSlice64141 MonoDirect64141 MonoAuto64141
def raw : List W := [33530903,33499499,33513149,37838,58288,64704]
def target : W := 33489151
def a0 : Anchor := ⟨[6,0,2,5,7,4,13,15,11,12,10,14,6,6,6,6,6,6,6,6,6,6,6,6,6],33553653,t1_12_15.target,t1_12_15.raw,[33499233,37060,33530901,57520,33512629],8,t1_12_15.lower⟩
def a1 : Anchor := ⟨[1,2,3,6,7,12,8,9,15,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],37838,t1_9_10.target,t1_9_10.raw,[32774,330,4748,37056,33664],7,t1_9_10.lower⟩
def a2 : Anchor := ⟨[2,4,7,9,10,12,14,15,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],54932,t1_8_24.target,t1_8_24.raw,[33812,22164,37508,49808,54400],6,t1_8_24.lower⟩
def a3 : Anchor := ⟨[0,2,3,4,5,7,9,10,11,12,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33513149,t1_11_9.target,t1_11_9.raw,[33489941,33490985,4748,17072,23680],8,t1_11_9.lower⟩
def a4 : Anchor := ⟨[3,5,6,7,8,9,11,12,13,14,15,3,3,3,3,3,3,3,3,3,3,3,3,3,3],64488,t1_11_23.target,t1_11_23.raw,[10600,23208,37832,58272,63680],7,t1_11_23.lower⟩
def a5 : Anchor := ⟨[1,4,2,5,3,0,15,8,13,9,10,11,1,1,1,1,1,1,1,1,1,1,1,1,1],33533759,t1_12_28.target,t1_12_28.raw,[41776,33550,33530903,33499435,33492541],8,t1_12_28.lower⟩
def a6 : Anchor := ⟨[0,2,6,1,3,10,13,11,15,12,8,6,6,6,6,6,6,6,6,6,6,6,6,6,6],33537359,t1_11_29.target,t1_11_29.raw,[48192,33530887,33496077,33499467,37198],8,t1_11_29.lower⟩
def a7 : Anchor := ⟨[0,2,3,4,5,7,10,11,12,14,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],33512637,t1_10_8.target,t1_10_8.raw,[33489941,33490985,4236,16560],7,t1_10_8.lower⟩
def a8 : Anchor := ⟨[4,5,1,7,6,14,13,9,8,15,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4],58354,t1_10_12.target,t1_10_12.raw,[17072,40978,8546,57536,33730],7,t1_10_12.lower⟩
def a9 : Anchor := ⟨[5,6,7,13,14,15,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],57568,t1_6_7.target,t1_6_7.raw,[8288,16544,32960],4,t1_6_7.lower⟩
def a10 : Anchor := ⟨[1,4,0,2,13,15,10,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],33530903,t1_7_19.target,t1_7_19.raw,[40976,33497091,32774,33489941],5,t1_7_19.lower⟩
def a11 : Anchor := ⟨[6,5,7,11,12,13,15,14,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6],63712,t1_8_13.target,t1_8_13.raw,[10336,37056,22688,57504],5,t1_8_13.lower⟩
def a12 : Anchor := ⟨[0,2,6,4,5,7,10,11,12,14,10,10,10,10,10,10,10,10,10,10,10,10,10,10,10],33512693,t1_10_8.target,t1_10_8.raw,[33489941,33491041,4292,16560],7,t1_10_8.lower⟩
def a13 : Anchor := ⟨[0,1,2,3,13,10,11,15,8,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33533711,t1_10_21.target,t1_10_21.raw,[33530887,33499403,33492493,33550],7,t1_10_21.lower⟩
def a14 : Anchor := ⟨[0,4,5,13,10,11,9,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13],33500721,t1_7_26.target,t1_7_26.raw,[33498129,33499169,8752,33492529],5,t1_7_26.lower⟩
def a15 : Anchor := ⟨[0,4,5,10,11,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33492529,t1_6_7.target,t1_6_7.raw,[33489937,33490977,560],4,t1_6_7.lower⟩
def a16 : Anchor := ⟨[1,5,0,3,13,8,11,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],33499435,t1_7_19.target,t1_7_19.raw,[8480,33497091,266,33490985],5,t1_7_19.lower⟩
def a17 : Anchor := ⟨[3,5,7,9,11,12,14,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],23208,t1_7_11.target,t1_7_11.raw,[2088,4744,17056,22656],5,t1_7_11.lower⟩
def a18 : Anchor := ⟨[0,4,5,10,11,14,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33508401,t1_6_7.target,t1_6_7.raw,[33489937,33490977,16432],4,t1_6_7.lower⟩
def a19 : Anchor := ⟨[5,0,6,1,3,13,11,8,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],33499499,t1_8_25.target,t1_8_25.raw,[8480,10304,33497091,33490985,330],6,t1_8_25.lower⟩
def a20 : Anchor := ⟨[0,6,1,3,13,11,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33499467,t1_7_19.target,t1_7_19.raw,[10304,33497091,33490953,330],5,t1_7_19.lower⟩
def a21 : Anchor := ⟨[0,1,2,3,13,10,11,15,8,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33537295,t1_10_21.target,t1_10_21.raw,[33530887,33499403,33496077,37134],7,t1_10_21.lower⟩
def a22 : Anchor := ⟨[0,2,3,10,11,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33496077,t1_6_7.target,t1_6_7.raw,[33489925,33490953,4108],4,t1_6_7.lower⟩
def a23 : Anchor := ⟨[0,2,3,10,11,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33492493,t1_6_7.target,t1_6_7.raw,[33489925,33490953,524],4,t1_6_7.lower⟩
def a24 : Anchor := ⟨[4,5,1,13,9,15,8,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],41778,t1_7_11.target,t1_7_11.raw,[560,40978,8482,33538],5,t1_7_11.lower⟩
def a25 : Anchor := ⟨[5,6,7,8,9,13,14,15,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5],58336,t1_8_13.target,t1_8_13.raw,[8544,17056,33728,57536],5,t1_8_13.lower⟩
def a26 : Anchor := ⟨[0,1,2,13,10,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33530887,t1_6_7.target,t1_6_7.raw,[33497091,33489925,32774],4,t1_6_7.lower⟩
def a27 : Anchor := ⟨[2,4,7,15,10,12,14,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15],54420,t1_7_26.target,t1_7_26.raw,[33812,36996,49296,21652],5,t1_7_26.lower⟩
def a28 : Anchor := ⟨[6,4,5,7,13,15,14,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6],57584,t1_7_19.target,t1_7_19.raw,[40976,8288,32960,16560],5,t1_7_19.lower⟩
def a29 : Anchor := ⟨[0,4,5,13,10,11,14,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13,13],33516593,t1_7_26.target,t1_7_26.raw,[33498129,33499169,24624,33508401],5,t1_7_26.lower⟩
def a30 : Anchor := ⟨[2,4,7,9,10,12,14,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],22164,t1_7_11.target,t1_7_11.raw,[1044,4740,17040,21632],5,t1_7_11.lower⟩
def a31 : Anchor := ⟨[3,6,7,8,9,15,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],33736,t1_6_7.target,t1_6_7.raw,[328,648,32960],4,t1_6_7.lower⟩
def a32 : Anchor := ⟨[3,6,7,12,8,9,15,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7],37832,t1_7_11.target,t1_7_11.raw,[328,4744,37056,33664],5,t1_7_11.lower⟩
def a33 : Anchor := ⟨[1,2,3,15,8,9,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],33550,t1_6_7.target,t1_6_7.raw,[32774,266,524],4,t1_6_7.lower⟩
def a34 : Anchor := ⟨[2,6,1,3,15,12,8,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2],37198,t1_7_19.target,t1_7_19.raw,[36928,32774,4108,330],5,t1_7_19.lower⟩
def a35 : Anchor := ⟨[0,6,2,13,10,15,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33530949,t1_6_7.target,t1_6_7.raw,[33497153,33489925,32836],4,t1_6_7.lower⟩
def a36 : Anchor := ⟨[6,5,7,11,12,14,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6],22752,t1_6_7.target,t1_6_7.raw,[2144,4288,16544],4,t1_6_7.lower⟩
def a37 : Anchor := ⟨[0,2,6,10,11,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33496133,t1_6_7.target,t1_6_7.raw,[33489925,33491009,4164],4,t1_6_7.lower⟩
def a38 : Anchor := ⟨[0,1,3,13,11,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],33499403,t1_6_7.target,t1_6_7.raw,[33497091,33490953,266],4,t1_6_7.lower⟩
def a39 : Anchor := ⟨[1,6,2,7,3,15,8,9,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3],33742,t1_8_17.target,t1_8_17.raw,[32774,32960,330,652],5,t1_8_17.lower⟩
def a40 : Anchor := ⟨[6,0,2,13,15,11,12,10,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6],33537093,t1_8_13.target,t1_8_13.raw,[33499201,36932,33530885,33496069],5,t1_8_13.lower⟩
def anchors : Array Anchor := #[a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,a22,a23,a24,a25,a26,a27,a28,a29,a30,a31,a32,a33,a34,a35,a36,a37,a38,a39,a40,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0,a0]
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem rootsOk : favAnchorsPass target anchors 6=true := by decide +kernel
def pd := poolChunk target anchors 6
def pe := poolRead target anchors 6
def db0 := pd 0 42 91 0x14218886000000801180000020c480000004193000000000160000004095420942188c60004044120400000208420002048220c0000018a4300041841234c008320cc5000518622180000018a470000006113000000186400000004090c000c02068600050041a1400000102470000008191800000106450000008192000000106400004044020c000000001400020c8321400101100870000008090400101104800000004010c00000000130000004011c00000204460000008112000000000120000006193400040106830002048321400000000110000006190c0000000010000000619180000010648000000209040000020e4600000082920000000000f0000006113800000104470004188321800148184850000004110c00142080800000000001c000001044d0000006191c000001824000000040130000000824700000000018000000000b00000041100000000000a000000829140000000009000204622180000018a45000000409000000008240000000000200000010048000000621180000020c450000004190c00000000030000004110400000106470000008190400141188860003048321400000000050000002011000041104810000002090c0000000002000204802000000000001000000801000000000000
theorem db0Ok : poolDBValid target db0 := fav_packed_db_ok rootsOk 0 42 91 _
def db1 := pd 92 42 91 0x1884e0000000008420948080c00825086131400000184420002048220400000208450000004013400146080800000000008020946080c0000504612140014620c8600000041108001441848500051020200000000824d0005248321800105184850003144120c00083080800000006113400000188580000000007c000831848500031020a14000831048500000060134a08c2208c400000061920001011008400040c81a04c2901104c30004044121c000000001c00000083100001010808000000000034000c320c800004044120c000001844500000000078000001044c000000209140000020c4600000000074000831068500000082120000000825c000104412300000008048286304203000008318a8500000060934000001004520241041314c008120cc810241060334001051068818a20483318000000001b00000080908001030828130a1044130c000411048700000000038000000001a00000000064000002084000000000060000c108080000304612140008120c8600000040110000411048300000020100000001824300030841234000c4188860000000005c0014018a8000050040a140000018247000000409140000018a400001048220c0000018451000204802180008120c88000000609040000020843
theorem db1Ok : poolDBValid target db1 := fav_packed_db_ok rootsOk 92 42 91 _
def db2 := MapTree.node 91 (pe 0x18245).1 db0 db1
theorem db2Ok : poolDBValid target db2 := ⟨favReadPass rootsOk 0x18245,db0Ok,db1Ok⟩
def db3 := pd 184 42 91 0x2045331030020b0c0008018a8500050061a18001072008528220040b00000801028000030020a0c40946082c300000061178000000001500051820a0c000832088300020c81a1480041104cd00000000098000001804a00030061a18001040808420020462318000000002500000081914000000002400000082118c00c120cc50005086121820942184c60825182030c00146080830000002010400142188850005204020000000000230825204030020942188c50000002011c000002004800000041110000c1080870000004112000081188850000008110000141188850003042020c001012048500000062114000001844600041c62214001051848600030c40200000830808300000020134a0882208c30004042021cc0101100c0300104623140010110080000104622140010108083000000401000000008043000000411142008320ec60000008211020143106c300020c83a18000001065300000040910001431068300000000010000001844400020c83200001052008520040441334000c020e860000006014c80141188c600000000088000002044500000061914000c418485000408612340008320c8600050c4120c0000020243000518402100014220c860005184120c0000020841000508612140000020045
theorem db3Ok : poolDBValid target db3 := fav_packed_db_ok rootsOk 184 42 91 _
def db4 := pd 276 53 91 0x50c60a0c00000000300880000010010285000000200c54000000020060a0c0000000030caa0000000010655000500409006300008050c62b0c0000020e411080000000018a44000000a18c54180000050061a00000002801050a0000004018680000000400c54180000000061160000002063011a000000c510485000000000413100000020c81a1800000286205060000014010680000000801034300000010041a000000020020d0a0000008010283000304a110263000000314412000008128c201860000014220486000000a30804180030040441300001800822098a000000c020281000000201064280000030060a340000020820908000c5140106c0000610a008362800000314832000000018a4010a000208c420cc00001046210062800000000611800000008241102000000c420085000000621064000000031482200000c12842098c0000010310081000000a1082430000825084131800000000200820000000010446000000000c42a80000050882218000000003109a000000000804c0000000000014000000000409040000000020c820000000018045000000001072280000010481200000002024110c0000014018284000100a18c361800000000609100000028630d0600000000000270000000004123000000000621640000010630502000c0081200c6000000418c34300000050c20a0c0000018a2050000060942186c6000000829004300008020c62b14000002001050a000000002025300041c4008160000182520823208098428030e0c000000c120493182620600418180000040020a540000029041110000001000828d
theorem db4Ok : poolDBValid target db4 := fav_packed_db_ok rootsOk 276 53 91 _
def db5 := MapTree.node 275 (pe 0xc2140186c6).1 db3 db4
theorem db5Ok : poolDBValid target db5 := ⟨favReadPass rootsOk 0xc2140186c6,db3Ok,db4Ok⟩
def db6 := MapTree.node 183 (pe 0x14808080).1 db2 db5
theorem db6Ok : poolDBValid target db6 := ⟨favReadPass rootsOk 0x14808080,db2Ok,db5Ok⟩
def pairsData : List (Row × Row) := [(0,8),(0,9),(0,10),(0,11),(0,12),(0,13),(1,8),(1,12),(1,13),(1,15),(2,8),(2,9),(2,10),(2,12),(2,13),(2,15),(3,8),(3,9),(3,11),(3,12),(4,9),(4,10),(4,11),(4,12),(4,13),(4,14),(4,15),(5,8),(5,9),(5,11),(5,13),(5,14),(6,8),(6,11),(6,12),(6,13),(6,15),(7,9),(7,12),(7,14),(7,15)]
def ps := decodePairs pairsData
def acts : List (Action target raw) := []
def words : Array W := #[60,330,4748,8554,17072,17076,17402,21180,32774,33102,37056,37062,37838,41342,49846,58288,58294,58362,58366,61654,62462,64704,33489941,33490271,33490985,33490989,33492029,33494165,33494685,33495725,33497091,33497155,33497379,33497419,33499499,33500543,33501839,33504239,33505969,33506997,33508025,33513149,33514163,33523759,33526997,33528041,33528815,33530903,33531231,33532271,33532991,33533311,33534147,33535191,33535647,33535967,33536199,33536495,33537007,33547187,33548215,33548499,33549241,33549307,33553623]
def nd := structPlanChunk words ps 7 41 10
def ne := structPlanRead words ps 7 41 10
def v2 : MapTree PlanNode := .nil
theorem v2Ok : Consistent target raw 2 v2 := trivial
def v3 : MapTree PlanNode := .nil
theorem v3Ok : Consistent target raw 3 v3 := trivial
def v4 : MapTree PlanNode := .nil
theorem v4Ok : Consistent target raw 4 v4 := trivial
def j5 := hybridNode acts v4 db6 4
theorem chk5 {tab : MapTree PlanNode} (h : tab.all j5=true) : Consistent target raw 5 tab := hybridLevel (T:=target) (raw:=raw) (k:=4) (db:=db6) (acts:=acts) (prev:=v4) (tab:=tab) v4Ok db6Ok h
def v5b0 := nd 1 0x0 1 0x2da62a004047b5188811a6
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v5b0Ok : Consistent target raw 5 v5b0 := chk5 (tab:=v5b0) (by decide +kernel)
def j6 := hybridNode acts v5b0 db6 5
theorem chk6 {tab : MapTree PlanNode} (h : tab.all j6=true) : Consistent target raw 6 tab := hybridLevel (T:=target) (raw:=raw) (k:=5) (db:=db6) (acts:=acts) (prev:=v5b0) (tab:=tab) v5b0Ok db6Ok h
def v6b0 := nd 11 0x784e4db23355c6a5f34639bbe5d6a34eb1782342f02f000 17 0x14f091a21063d92f5a314a2753cc4688628f6ac86294461d4f311a21863daaf1888d9875b4c5400a28f6acc6294409e71a6adee0c970480812c0404867981ed46294469b7ce37851c80311e2004006982a4978c5288d3a1a43b8241ca8f64313a230e8788cc09052a3d90c4470c3d35ca5eb58129569d6a150282000c0d64db03da8952896febf6fabd6f62c649200002491000786301c18592687b016a512b54733c020ca8f5e314a200f7ae298adf44aae914400002a210400deccb04578b528952a21dc220e547af189cc0175b42540080951ed86220469d0d0196120e547af181d11a75b42540080951ebc4a20469d6d095002823d78c148811a7
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v6b0Ok : Consistent target raw 6 v6b0 := chk6 (tab:=v6b0) (by decide +kernel)
def j7 := hybridNode acts v6b0 db6 6
theorem chk7 {tab : MapTree PlanNode} (h : tab.all j7=true) : Consistent target raw 7 tab := hybridLevel (T:=target) (raw:=raw) (k:=6) (db:=db6) (acts:=acts) (prev:=v6b0) (tab:=tab) v6b0Ok db6Ok h
theorem br7 {v l r} (h : j7 v=true) (hl : Consistent target raw 7 l) (hr : Consistent target raw 7 r) : Consistent target raw 7 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=6) (db:=db6) (acts:=acts) (prev:=v6b0) v6b0Ok db6Ok h hl hr
def v7b0 := nd 13 0x1c02d76e78b26f837be95db6d55645ac8d24e7252c48f0c39df84ef770835b58d0b8b528a5e50fa771352169091638813b86bc15e000 33 0x60b82613575085922524524a34480e0ce9382193641522c178c5289ed6b4ea2ac2d2aaa8c3c926ca4a4000000012340024018cd61212c9b480f5eb462944d97ea7dd5c16edc2684b24924924800004d32344803198c2484f66881ebd60c5289a92a1eb61d2800000d13de426904102a3d78c56a513ebfa6629b961a5dc8d88da200000000000000006231d4c0fee4805578c54a5132da12a00404a8f66bc622046a12a21dc2292547af18a53a2031a66bba28e802280000320a01c91c2606f76802abc6294c8994e38984316547af18a52220514465b868e8132800004643b9e9d14900a8f5e314a444fdedc16365f5865a6800024d008580361000020563581a09ccf103da8c5288b370d6059538f0a585a2002a6000000000400000172800001a60a941ebc629446a2b0b0271e32ade2cd5c68800c1be2004004982a3d78c12a511a89c69ab637ee0cb880080001b2812007c6b2901209a607af18294a234f6050f4956c49802c8000f900000000000000207ca4a6806902a3d78c5288cbd7f605535f50f5ed247f07636c04080b0c0000000000000103e521248b481520bc6294461ef6c072dc349ba8006480a001813c2f04220882a3d78c5288bbdd373dc938d35491bb430a36c1440003834940cd66d00547af189d1187b1a71a34704200244b3b4985da00a8f5e3111c30f85e37e9dc15855469000041400000048d0001000ba604905bd11e07b518214a26a22f3ab671b00bb1036c200020001c19f2000306d82a3d78d18a513e377d74dedd9859249289208248049a492200170c0000000000080002610017a32c141ebc5a944da9e296ed984aaaaa29aa200aae501108e12207a32c131ebc62944d8de29a67859b57c6a8555000000000089a440150ceb20278a2c151cbc62944d8ae6d9adcf90e1a6d25c0000012d1200000000000190ce12023986c155e3148644ddae995f5804af28aa00000000072470901385b60aaf18a42a269c794a6af5ac0b224a3092492d94492d2449240c4630981ac9b607af14254a26beaa8c7e9a9c6f536c00240e00dd60012060840800000713104c0d6c0b03d78b52880b68f86d5578e8b461a4924924916130905a249200b66109a93c5b40aaf181111d6e0bc9ceac6f2b7ebc4f34944924925ac8924db692205f308c20ceed905578c0888e361b38d3da257459c8030880119ace5a4006d82a3d78c4408d3f054f6fdbe7065c08400000000000006da2000062339480964db05578c0888d35994951a3a42490001e279c04022da0547af181d1187
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b0Ok : Consistent target raw 7 v7b0 := chk7 (tab:=v7b0) (by decide +kernel)
def v7b1 := nd 13 0xc8de05ef6574db23548697935c97bc7d231f0937c939fdaf4d15658312d67ea3e49da110e085e425a8ea06862de0e903280ca000 32 0x14a51343d084b94030800000200000000034661208328151ee992f18a51450744d0f4350858ca440060c00000200000000034621248208151ec97ae18a51421a43b8241cabc1ec8629446214938984312547b65e314a5451585358fdc04e00228442400b08400000000000000260302fb1200f6abc629447deaaa6a71b1be8b80d154908c94924406c6000000000000001520b413998207b55e314a236e8788cc09032a3dbb218a51188b86e0ac2aaa8ad69c6dda6931550a1d95000c040804405340000000000000040d948492cc003daaf18a5118753c24688828f64bc60a5288c45ad514e36bda45808610201e30000000000000040d9484926d203d7ad18a51187538a0590c5951ebc62b5288c45f938deb7d5f17b1a901c2cb00000001148800543380e886cdb1007b018a5134e38bdeb8ce2b7d1a4807528c044120800000002c98d244476658804578c5289b55d4314bc6faa84db6db6dbadb4db6180036d98d1006b3084c01e6ca0f47af18a5135b19d6a75eebfaf5a47934da4a6b2369251369102998c2606f76c076bc60a528992a21dc220e55e0f5e31498030b684a801452a3db3318a510285b42540082951ecd78c5294145eb935f138d35581a4924984924d521253409240006435808096cdb03dab318a5135bbeddeb4612aea2a00940988000002200000000241213da2280f72bc60b5289f50d4eddbea8c2d1a49240048000000440361100653184c0de8ca03dc2f18a5137bd7d535edd8c59248a480412004493491000b26209c1bd99207b75e2d4a26c6f6fa6af5fa6c635b68005b6da0000071a205130000008000000002900809e88903daaf182d4a279c6f1b1ab0bd4b80024a0610400203b300000200000000009a4b4888c903daaf18a51027ac321c2e9aaa8bb0000001206110410009460000000000000201309810d81207b55e314a202f78ea7afdbb585a469b49249249362c91269b85a440ca630981bdd9007b45e314a265b425400819524cd78c12a51421a032c241ca8f66bc6290e8a302c1f7c9c6f32c92012468809cc0000000010000003f92021836c1524cd78c5289f0abeb02c1f0d2c928d220008cc0000000010000003f92021936c1522cd78c5289d6d0950020a547b35e254a2050b684a801451ecd78c14a51028
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b1Ok : Consistent target raw 7 v7b1 := chk7 (tab:=v7b1) (by decide +kernel)
def v7b2d := ne 0xe93a6bd69aa7afa355449b492692249004130000000004000000dc4809608b03d9af182d4a27
def v7b2 := planBranch v7b2d v7b0 v7b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v7b2Ok : Consistent target raw 7 v7b2 := br7 (v:=v7b2d) (by decide +kernel) v7b0Ok v7b1Ok
def j8 := hybridNode acts v7b2 db6 7
theorem chk8 {tab : MapTree PlanNode} (h : tab.all j8=true) : Consistent target raw 8 tab := hybridLevel (T:=target) (raw:=raw) (k:=7) (db:=db6) (acts:=acts) (prev:=v7b2) (tab:=tab) v7b2Ok db6Ok h
theorem br8 {v l r} (h : j8 v=true) (hl : Consistent target raw 8 l) (hr : Consistent target raw 8 r) : Consistent target raw 8 (planBranch v l r) := hybridBranchOk (T:=target) (raw:=raw) (k:=7) (db:=db6) (acts:=acts) (prev:=v7b2) v7b2Ok db6Ok h hl hr
def v8b0 := nd 14 0xb25aaeba6de83a9ad65d9928a32d879e0727c49d7d707daca652d7f059ad5104ed12624428fa039d4d5f2f60adb26e483e1ac052e0eb02a90478000 34 0x15152779de35d629d461b50a672082722300000060050000000033222255000214321000000033902130069b48151ebc6295089f2fbc693a6b4cb9271b9fa84e66608700c0086666666666e66666666666600ee660c0a80466422006f2042046e36882a3d78c529d13d19b6de338dea58200100c0011002040120c00000a0000000002673d3a0968151ebc6294a88145e37af61a6d19581b40145801249200600600408200200000000238c000002000000000265313f0968151ebc6294a89ec0bd74dac29e2c844985224000024924c20824b2482492514492414060000000008000001f0909288b60a8f5e314a344f83561868e8ab2a00000000000000964f880381eb40a8f66314a23cf49d354161b7d174124900482100000c00000001040c0080040248c69b031b960151ebc6294485f5ffb693a0bafbe8da0924807440800000000006184004002010c600000008000000013a801fdcb00a8f5e314a240f78edf5d65b86ce269124c329a89262691240140c4000080000000002773d3a2920151ebc62944781469989e75afe1b389aa95a4924929248924924928c2c9249288218c4000000000000002f5303fb920155e314844479eb0b4b5f9c776cb4d80d80006d81406cc0c20000c20401c4c400000000000000275303fb9200f5e305294479ef1a0a71aeb0dd16aacb68c4c0838908800183000800028a881200000008999108800000001908309a9305a40a8f5e314a23af64535b6ce34158dbf5e28920d36d34975124920f56d28924d929249244804d98c6d06476882a3d78c5288e3d3538e1b606fdbe53c7cc5af100062800501b0638000006db000489000270d652024134c151ebc6294469e90a1e71b3284a4a98a351079064009600da1240006d24080001d4c0000000008000103ed01008b4815283d78c5288c45455d5735bd0f4155538a2926f20924e26d89a248028980000000000000207de426904102a3d78c10a51188b72b0b4a9aa36aaa8a714492d12412ba4493ab4894492236da448041180000000000000206ca424976901ebc60a5288c3e0f79d5196e1b389b6d26da4db75245370c4db6d1032980000002000000807c2f04220882a3d78c5288b018b732f9c6b0cb4b80d36200db00001b903000003081007730000000400000000d85a09c4d103d78c14a51167a0b07c330aa12aec3f0946fa0000b036db6020409064000000000000201508800cc360a911ebc62944063099c693a6aedaeaaa3e6401400180001040c000000000000165020100027cce13031826c151ebc6095289f14a4ef3a0acc9c77cdf91b6ee8e39246db6eb6db6db6ffb5b6dbba2b2368900a7338c00082db0547af18a43a27c7e71c370927800028800aa228010080a040000000000000201709810cc360a915e314a202f49e2779e2338de387d08892356491593e142920610205a31a4808e6db0548af18a51350549d3590e1b7d1a4125680902280108001400000021030020010098300000004000000009a4008665b0547af18a51037c2e93d36bdbd67135b6cd8592602d1a646d120553384809e2db05482f18a513641415eb5461a5918c0000000000012490000000002040fa6719c900cb60a8f5ea510202f38e759b699605738d9e486492492492492400031896ec689240208c0000000000000102eb2037822c155e304290889e71c2e80c6f53ac2aa3c83010010c18a0080000000000369000004000953000000000000004098480de08b03d78c14214a27aa33acdaf4c870d9c4f64ac2492494924492492492892c9249288224c0000000000000402e13021986c155e314844405e71cb6dced69aac2f53ec00000336208037a8000103002000001008930000020000000000984b488adb03d78c14a51027a231fbd671a8cbb65b2da3180186000d96d1200194c612037a22c0f5e305a944d38da55864385d35551f6180000300000006e51000000c2040000000248c0000000000000402613021b86c0f5e305294405e71a3684aa2aa2e300000000000049241000000001020793794c4824930547af18a4c017
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b0Ok : Consistent target raw 8 v8b0 := chk8 (tab:=v8b0) (by decide +kernel)
def v8b1 := nd 14 0xadbaa36a2e673796ba4618c6a1b481c1f07771dc906ce99dd61b16ea565144c4d1126043c4f853980d193010ac526048111acc53b0f2c2740528000 34 0x271c7ea11c65555555554111550555015c80000000000200002213207b328407e3d78c5289f11a6b1fb909115d555554111550555595017480000000000000202210227932440783d78c5289e71a22f1d3750b76faa31105d25aa4944924800100024034ca200f460000010000000001309993d194200f74bc62944f444e378df54d5bb631e49649649246948a4020900128924d2448044980000000000040004d270476648803dbaf18a513f4738de784d35a85f54f236db6df6dbd5b6e36db0186c00db4d9440218c0000000010000003f12025932c401ecd78c5289e87a12a1a8a98a2e923edc7830c36ec7236d0204d300000000000a0040cc484126d2055f8f5e314a231146d0950d454c517491f8f06186dbae46da0408e600000000000400819290824da40abe1ebc62944622a2b92849c69aaf6923dbb0c057440eda001200026810331800000000000006064a066936802af07af18a51188a4287a128caae71a34f8c331436246da040022180000040000000206ca426916902a3dd2f18a51188a42c6b0e849c69aa34f461a8a2a01b16d80001b2880001a4c00000000000201036d2130bb40151edd78c5288c456138d3d56d5d601b01d1000200db01b440128c0000000010000003f12024134c151ecd78c5288d4523555614f55b421a4ea6e2402493081020980000000020000207e2424926902a3d9af18a51188a4690a7e9ea6271a10fb77326c2db6d80db400040ac60000000002000081b3909249840a8f64bc6294462290a2a87a128ca2e71a351b1c61400c30d891b681005330000008000000040d9c84d22920547af5c314a231138df579dbb66160a209249200c452010412400092692489008c30000000002000000ba4080e8cb100a0f5e314a27bd71fa6a71aa2fa3480552480122104800000000000408308004024cc0000000000000402e13221b02c401ebc6294405efaa0abac8707abb0d3ede7534d000010061844002b18000000000040080543600330d02afc7af18a510189c721c7eeac80ba4924d46124928da49249102e180000000000000c0542246330c82af07af18a51018a4e71d6b4dbc758a10f369aab2616ad85120da040ac630981bddb00abb5e314a26c830daeafa25435429880004000000492284c4d565a0547ba5ea51017d3271d1f3ac368cad4f01e01b00b3492400000000044d1200ec6000001000000000130981bc5b40aba5e3148444f38e1bc16999d58d809e0200a3892400000000000ac691200e660000000000010001349819ddb20ab75e3148444f637697ace37896012410328000101c980000100000010004c67a6456482a3db2f18a51028c029ca6af1bd6c936db6dbadb6da6db0db6036c36006d36dc6da201306319c195d920a8f6cbc62944f406234d6a76edc3389edb6db068c5b04608b6081a040c66309013d99207b55e314a26bcf26c1e71b00bb6038080c4823011040005330000000006000000fe400060db054a0f66bc6294514d58138d095756069400001408ddb1b440004e30000000004001000fc4808609b0547b35e304a9451bdd3d86d5d7ace35d5348cdfc9a6f2cad0200dc6c204a2066300000200040000009ccb4800db0547b35e314a205156df57ad61934e34d61a8827d250040041040c2200150c0000000010000403e12021906c151ecd78c52880c64d55705a64e34f5807927002c64005124800000000000000003f980000000020000005e2404b26d82acd78c521113deb9353556ce3581a31000052d80000183202da200000000040980000000020000006e2404b26d81ecd78c14a513d014bd314d4e34250a7db79b75b6db71b6e36db01b61b00371b6c3651009e359d80924cb0547b25e314a27b0271d36adbd6b0350d80030280016c0b446d10000002001eccf121358368151ec578c5289f07a0aae9c70dc24d600000090092480c200102a180000200000000805c2704320c82a3d82f18a51018
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b1Ok : Consistent target raw 8 v8b1 := chk8 (tab:=v8b1) (by decide +kernel)
def v8b2d := ne 0x271bcaf4ab6f5a10db6db6db6eb6db6db2d96db71b60b6db6c3610209b33a4e0864d90547b05e314a27
def v8b2 := planBranch v8b2d v8b0 v8b1
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v8b2Ok : Consistent target raw 8 v8b2 := br8 (v:=v8b2d) (by decide +kernel) v8b0Ok v8b1Ok
def j9 := hybridNode acts v8b2 db6 8
theorem chk9 {tab : MapTree PlanNode} (h : tab.all j9=true) : Consistent target raw 9 tab := hybridLevel (T:=target) (raw:=raw) (k:=8) (db:=db6) (acts:=acts) (prev:=v8b2) (tab:=tab) v8b2Ok db6Ok h
def v9b0 := nd 13 0x50f65671397bcb7e18fcaa54979e64c2e48f18c862c198000 15 0x3a7d3671a8c985d80000076500d48612227b32c401ebc62944da6d2788d7579de358ce28b6db45bbdd6ddadbaa76e169655b6c68104398000000000040000442600f36d02afc7af18a513d2788d35a6de3754e27b6d16dbb5b754edc2d2cab6dc2eb1a041026000000000000010110811bcdb20abc1ebc62944f4452978e9b5651f96d055d4e2a94949114c039111311111120a81021910a090990081528000001000000000130989bc5b40a8f74bc62944f4458b78d35a6d0564ce288bae92f044924a4c108d292a4908d2207e300000000000080009a4e0ceed90547b75e314a27a22afa6b4daea859c4f25866b60960125023928023224518408204c0000000010000003f12025936c151ecd78c5289f65d9314cb756a12939c682a034d5c800051bc802cc980029cac281bab28080820181000080170820000000000000013a981fdc900a8f5e314a23cf51d2338d05425266b6b95b8ddb6db6dacb2cbb6dac18d90d1043980000000000000206ca424936902a3d78c5288c3e6179e5b51d27414e3a6a2082010de009241249350053208206004002012660000000800000001b0b41389a20a8f5e314a22cfa6e2349de7415a1389eaadb424b5892492b50b4b4ad490b10691044980000000010000005d2000716d82a507af18a513d275c5018a505a6deb38a292443295557409c124caa9431a4ca091042980000000000000205d6406f04582a3d78c10a513deb51ef738de3499a485c449b2492490b48d52492105a4424410e6000004000000000131969105b60a8f5e314a204f855054262338d4b7add6886f178e24f65e2c179dccd6414e36d9091045980000000000000805c2604330d82a3d78c52880bce351e2238502a8000552806a4709013cdb60aaf18a42226a0b11b72712556545225506520704309013ddb607af18294a26
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v9b0Ok : Consistent target raw 9 v9b0 := chk9 (tab:=v9b0) (by decide +kernel)
def j10 := hybridNode acts v9b0 db6 9
theorem chk10 {tab : MapTree PlanNode} (h : tab.all j10=true) : Consistent target raw 10 tab := hybridLevel (T:=target) (raw:=raw) (k:=9) (db:=db6) (acts:=acts) (prev:=v9b0) (tab:=tab) v9b0Ok db6Ok h
def v10b0 := nd 1 0x0 1 0xa0288a768e9c4b4013010052041088400040ac6309013cdb60a8f5e314a26
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem v10b0Ok : Consistent target raw 10 v10b0 := chk10 (tab:=v10b0) (by decide +kernel)
def rootNode : PlanNode := ⟨[],ps 0x10020012f,codes 10 0 0x0⟩
set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem lower : Lower raw target 11 := root_plan (T:=target) (raw:=raw) (k:=10) (db:=db6) (tab:=v10b0) (acts:=acts) v10b0Ok db6Ok rootNode (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end t1_16_22

namespace MixedCase
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open MonoFront64141 MonoSlice64141
def fn (x : Fin 6 → Bool) := (16927035114738215040 : Nat).testBit (tableIndex x)
def witness : Circuit := ⟨[⟨.and, [0,1]⟩, ⟨.and, [1,2]⟩, ⟨.or, [2,4]⟩, ⟨.and, [2,5]⟩, ⟨.or, [3,4]⟩, ⟨.and, [0,10]⟩, ⟨.or, [3,9]⟩, ⟨.or, [7,11]⟩, ⟨.and, [8,12]⟩, ⟨.or, [6,14]⟩, ⟨.and, [13,15]⟩],16⟩
theorem upper : HasCircuitSize 6 fn 11 :=
  ⟨witness,by simp [witness,FanInTwo],by decide,by decide +kernel⟩
def mRows : List Nat := [11, 14, 13, 7, 25, 19, 38, 53, 22, 21, 41, 35, 37, 58, 49, 60, 11, 11, 11, 11, 11, 11, 11, 11, 11]
def mSample (r : Row) (i : Fin 6) := (mRows.getD r.val 0).testBit i.val
def mInput : List W := [33513149, 33499499, 37838, 33530903, 58288, 64704]
theorem evInput : ∀ r : Row, mInput.map (fun w => obs w r)=List.ofFn (mSample r) := by decide +kernel
theorem evOutput : ∀ r : Row, obs t1_16_22.target r=fn (mSample r) := by decide +kernel
theorem supplies : mInput.all (numAvail t1_16_22.raw)=true := by decide +kernel
theorem monoLower (C : Circuit) (mono : Monotone2 C) (ev : ∀ x, C.eval (List.ofFn x)=fn x) : 11 ≤ C.size := by
  let roots := t1_16_22.raw.map obs
  have carry : ∀ w ∈ mInput.map obs, MonoContract64141.Avail roots w := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact numAvail_sound (List.all_eq_true.mp supplies _ hv)
  have lg : ∀ g∈C.gates,legal g := by intro g hg;simpa [legal] using mono g hg
  obtain ⟨st,hs,ho⟩ := circuit_reach_aux (p:=0) (roots:=roots) rfl carry C.gates lg
  have last := rd_available ho C.output
  have eq : rd (C.gates.foldl wireStep (mInput.map obs)) C.output=obs t1_16_22.target := by
    funext r
    rw [←eval_rd,eval_scan,List.map_map]
    change C.eval (mInput.map (fun w => obs w r))=_
    rw [evInput,evOutput]
    exact ev _
  exact t1_16_22.lower _ st (by simpa [roots,PEqualNP.CircuitLowerBounds.Circuit.size] using hs) (eq ▸ last)
end MixedCase

namespace GraphWideHeader

open PEqualNP.CircuitLowerBounds
abbrev Row := Fin 256
abbrev Wire := Row → Bool
def bin (d a b : Nat) : Nat :=
  match d with
  | 0 => a &&& b
  | 1 => a ||| b
  | 2 => a ^^^ (a &&& b)
  | _ => b ^^^ (a &&& b)
def flipOp (d : Nat) : Nat :=
  match d with
  | 2 => 3
  | 3 => 2
  | _ => d
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma bin_comm_flip (d : Nat) (hd : d < 4) (a b : Nat) : bin d a b = bin (flipOp d) b a := by
  interval_cases d <;> simp [bin, flipOp, Nat.and_comm, Nat.or_comm]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma flipOp_lt {d : Nat} (hd : d < 4) : flipOp d < 4 := by
  interval_cases d <;> decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testBit_bin (d a b r : Nat) :
    (bin d a b).testBit r =
      match d with
      | 0 => a.testBit r && b.testBit r
      | 1 => a.testBit r || b.testBit r
      | 2 => a.testBit r && !b.testBit r
      | _ => !a.testBit r && b.testBit r := by
  rcases d with _ | _ | _ | d <;>
    simp [bin, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] <;>
    cases a.testBit r <;> cases b.testBit r <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma bin_lt (d a b : Nat) (ha : a < 2^256) (hb : b < 2^256) : bin d a b < 2^256 := by
  have h1 : ∀ x y : Nat, x < 2^256 → y < 2^256 → (x &&& y) < 2^256 := fun x y hx _ =>
    Nat.lt_of_le_of_lt Nat.and_le_left hx
  have h2 : ∀ x y : Nat, x < 2^256 → y < 2^256 → (x ||| y) < 2^256 := fun x y hx hy =>
    Nat.or_lt_two_pow hx hy
  have h3 : ∀ x y : Nat, x < 2^256 → y < 2^256 → (x ^^^ y) < 2^256 := fun x y hx hy =>
    Nat.xor_lt_two_pow hx hy
  rcases d with _ | _ | _ | d
  · exact h1 a b ha hb
  · exact h2 a b ha hb
  · exact h3 a (a &&& b) ha (h1 a b ha hb)
  · exact h3 b (a &&& b) hb (h1 a b ha hb)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma bin_bit0 (d a b : Nat) (ha : a.testBit 0 = false) (hb : b.testBit 0 = false) :
    (bin d a b).testBit 0 = false := by
  rw [testBit_bin]
  rcases d with _ | _ | _ | d <;> simp [ha, hb]
def Live (T : Nat) : Nat → Finset Nat → Prop
  | 0, S => S = {T} ∧ T ≠ 0
  | k + 1, S => ∃ (U : Finset Nat) (a b d : Nat),
      d < 4 ∧ S = insert a (insert b U) ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live T k (insert (bin d a b) U)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma live_nonzero {T k S} (h : Live T k S) : ∀ a ∈ S, a ≠ 0 := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, hT⟩ := h; simpa using hT
  | succ k ih =>
    obtain ⟨U, a, b, d, _, rfl, ha, hb, _, _, tail⟩ := h
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    exact ih tail x (Finset.mem_insert_of_mem hx)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma live_size {T k S} (h : Live T k S) : S.card ≤ k + 1 := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := h; simp
  | succ k ih =>
    obtain ⟨U, a, b, d, _, rfl, _, _, _, hf, tail⟩ := h
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    have ht := ih tail
    rw [Finset.card_insert_of_notMem hu] at ht
    have h1 := Finset.card_insert_le a (insert b U)
    have h2 := Finset.card_insert_le b U
    omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma live_sep {T k S} (h : Live T k S) {r s : Nat} (hd : T.testBit r ≠ T.testBit s) :
    ∃ a ∈ S, a.testBit r ≠ a.testBit s := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := h; exact ⟨T, by simp, hd⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, _, rfl, _, _, _, _, tail⟩ := h
    obtain ⟨v, hv, hvd⟩ := ih tail
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ha : a.testBit r = a.testBit s
      · refine ⟨b, by simp, fun hb => hvd ?_⟩
        rw [testBit_bin, testBit_bin, ha, hb]
      · exact ⟨a, by simp, ha⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hvd⟩
abbrev SWire := Bool × Nat
def swZero : SWire := (false, 0)
def swFlip (a : SWire) : SWire := (!a.1, a.2)
def opIdx (s t : Bool) : Nat := if s then (if t then 1 else 3) else (if t then 2 else 0)
def swMeet (a b : SWire) : SWire := (a.1 && b.1, bin (opIdx a.1 b.1) a.2 b.2)
def swJoin (a b : SWire) : SWire := swFlip (swMeet (swFlip a) (swFlip b))
def swRead (j : Nat) (a : SWire) : Bool := a.1 != a.2.testBit j
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_zero (j : Nat) : swRead j swZero = false := by simp [swRead, swZero]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_flip (j : Nat) (a : SWire) : swRead j (swFlip a) = !(swRead j a) := by
  cases a with | mk s v => cases s <;> cases h : v.testBit j <;> simp [swRead, swFlip, h]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_meet (j : Nat) (a b : SWire) : swRead j (swMeet a b) = (swRead j a && swRead j b) := by
  obtain ⟨s, u⟩ := a; obtain ⟨t, v⟩ := b
  cases s <;> cases t <;> cases hu : u.testBit j <;> cases hv : v.testBit j <;>
    simp [swRead, swMeet, opIdx, testBit_bin, hu, hv]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_join (j : Nat) (a b : SWire) : swRead j (swJoin a b) = (swRead j a || swRead j b) := by
  simp only [swJoin, swRead_flip, swRead_meet]
  cases swRead j a <;> cases swRead j b <;> rfl
def swGate (w : List SWire) (g : Gate) : SWire :=
  let arg := fun i => w.getD i swZero
  match g.op, g.inputs with
  | .not, xs => swFlip (arg (xs.headD w.length))
  | .and, [] => swFlip swZero
  | .or, [] => swZero
  | .and, [i] | .or, [i] => arg i
  | .and, i :: j :: _ => swMeet (arg i) (arg j)
  | .or, i :: j :: _ => swJoin (arg i) (arg j)
  | _, _ => swZero
def swExec (gs : List Gate) (w : List SWire) : List SWire :=
  gs.foldl (fun w g => w ++ [swGate w g]) w
def isBin (g : Gate) : Bool := match g.op with | .not => false | _ => true
def reps (w : List SWire) : List Nat := w.map Prod.snd
def simple (w : List SWire) (z : Nat) : Prop := z = 0 ∨ z ∈ reps w
def priced (w : List SWire) (paid : Bool) (z : Nat) : Prop :=
  simple w z ∨ (paid = true ∧ ∃ d < 4, ∃ a ∈ reps w, ∃ b ∈ reps w, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ z = bin d a b)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma bin_eq_cases (d a b : Nat) (hd : d < 4) (h : a = 0 ∨ b = 0 ∨ a = b) :
    bin d a b = 0 ∨ bin d a b = a ∨ bin d a b = b := by
  rcases h with rfl | rfl | rfl <;> interval_cases d <;> simp [bin]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma opIdx_lt (s t : Bool) : opIdx s t < 4 := by cases s <;> cases t <;> decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma get_simple (w : List SWire) (i : Nat) : simple w (w.getD i swZero).2 := by
  simp only [List.getD_eq_getElem?_getD]
  cases eq : w[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (List.mem_map.mpr ⟨a, List.mem_of_getElem? eq, rfl⟩)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma made_priced (w : List SWire) (d : Nat) (a b : SWire) (hd : d < 4)
    (pa : simple w a.2) (pb : simple w b.2) : priced w true (bin d a.2 b.2) := by
  by_cases h : a.2 = 0 ∨ b.2 = 0 ∨ a.2 = b.2
  · rcases bin_eq_cases d a.2 b.2 hd h with e | e | e
    · exact Or.inl (Or.inl e)
    · rw [e]; exact Or.inl pa
    · rw [e]; exact Or.inl pb
  · push Not at h
    exact Or.inr ⟨rfl, d, hd, a.2, pa.resolve_left h.1, b.2, pb.resolve_left h.2.1, h.1, h.2.1, h.2.2, rfl⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swGate_priced (w : List SWire) (g : Gate) : priced w (isBin g) (swGate w g).2 := by
  obtain ⟨op, xs⟩ := g
  cases op with
  | and =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (get_simple w i)
    · exact made_priced w _ _ _ (opIdx_lt _ _) (get_simple w i) (get_simple w j)
  | or =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (get_simple w i)
    · exact made_priced w _ _ _ (opIdx_lt _ _) (get_simple w i) (get_simple w j)
  | not => exact Or.inl (get_simple w _)
  | _ => exact Or.inl (Or.inl rfl)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swGate_lt (w : List SWire) (hw : ∀ u ∈ w, u.2 < 2^256 ∧ u.2.testBit 0 = false) (g : Gate) :
    (swGate w g).2 < 2^256 ∧ (swGate w g).2.testBit 0 = false := by
  have hz : (0 : Nat) < 2^256 ∧ (0 : Nat).testBit 0 = false := ⟨by decide, by decide⟩
  have hg (i : Nat) : (w.getD i swZero).2 < 2^256 ∧ (w.getD i swZero).2.testBit 0 = false := by
    simp only [List.getD_eq_getElem?_getD]
    cases eq : w[i]? with
    | none => exact hz
    | some a => exact hw a (List.mem_of_getElem? eq)
  obtain ⟨op, xs⟩ := g
  cases op with
  | and =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact hz
    · exact hg i
    · exact ⟨bin_lt _ _ _ (hg i).1 (hg j).1, bin_bit0 _ _ _ (hg i).2 (hg j).2⟩
  | or =>
    rcases xs with _ | ⟨i, _ | ⟨j, t⟩⟩
    · exact hz
    · exact hg i
    · exact ⟨bin_lt _ _ _ (hg i).1 (hg j).1, bin_bit0 _ _ _ (hg i).2 (hg j).2⟩
  | not => exact hg (xs.headD w.length)
  | _ => exact hz
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swExec_lt (gs : List Gate) (w : List SWire)
    (hw : ∀ u ∈ w, u.2 < 2^256 ∧ u.2.testBit 0 = false) :
    ∀ u ∈ swExec gs w, u.2 < 2^256 ∧ u.2.testBit 0 = false := by
  induction gs generalizing w with
  | nil => exact hw
  | cons g gs ih =>
    apply ih
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hw u hu
    · rw [List.mem_singleton.mp hu]; exact swGate_lt w hw g
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swRead_get (j : Nat) (w : List SWire) (i : Nat) :
    (w.map (swRead j)).getD i false = swRead j (w.getD i swZero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp [swRead_zero]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swGate_read (w : List SWire) (g : Gate)
    (legal : (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) (j : Nat) :
    swRead j (swGate w g) = g.op.eval (g.inputs.map fun i => (w.map (swRead j)).getD i false) := by
  simp_rw [swRead_get]
  obtain ⟨op, xs⟩ := g
  obtain ⟨hop, hlen⟩ := legal
  rcases hop with rfl | rfl | rfl <;>
    rcases xs with _ | ⟨i, _ | ⟨k, _ | ⟨h, rest⟩⟩⟩ <;>
    simp_all [swGate, GateOp.eval, swRead_flip, swRead_meet, swRead_join, swRead_zero]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swExec_read (j : Nat) (gs : List Gate) (w : List SWire)
    (legal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2) :
    (swExec gs w).map (swRead j) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (swRead j)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (swExec gs (w ++ [swGate w g])).map (swRead j) = _
    rw [ih _ (fun v hv => legal v (List.mem_cons_of_mem _ hv))]
    simp [swGate_read w g (legal g List.mem_cons_self) j]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma pull_live {T k S w z p} (h : Live T k S) (op : priced w p z)
    (sub : ∀ a ∈ S, a ∈ reps w ++ [z]) :
    ∃ l V, l ≤ k + p.toNat ∧ Live T l V ∧ ∀ a ∈ V, a ∈ reps w := by
  by_cases needed : z ∈ S
  · by_cases avail : z ∈ reps w
    · refine ⟨k, S, by omega, h, fun a ha => ?_⟩
      rcases (by simpa using sub a ha : a ∈ reps w ∨ a = z) with old | rfl
      · exact old
      · exact avail
    · rcases op with easy | ⟨rfl, d, hd, a, ha, b, hb, na, nb, ab, rfl⟩
      · rcases easy with rfl | hm
        · exact (live_nonzero h 0 needed rfl).elim
        · exact (avail hm).elim
      · let U := S.erase (bin d a b)
        have tail : Live T k (insert (bin d a b) U) := by
          simpa [U, Finset.insert_erase needed] using h
        have old (x : Nat) (hx : x ∈ U) : x ∈ reps w := by
          obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hx
          exact (by simpa using sub x mem : x ∈ reps w ∨ x = bin d a b).resolve_right ne
        have fresh : bin d a b ∉ insert a (insert b U) := by
          intro eq
          rcases Finset.mem_insert.mp eq with e | h'
          · exact avail (e.symm ▸ ha)
          rcases Finset.mem_insert.mp h' with e | u
          · exact avail (e.symm ▸ hb)
          · exact avail (old _ u)
        exact ⟨k + 1, insert a (insert b U), by simp,
          ⟨U, a, b, d, hd, rfl, na, nb, ab, fresh, tail⟩, by simpa using And.intro ha (And.intro hb old)⟩
  · exact ⟨k, S, by omega, h, fun a ha => (by simpa [show a ≠ z from fun e => needed (e ▸ ha)] using sub a ha)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma extract_live {T} (hT : T ≠ 0) (gs : List Gate) (w : List SWire)
    (found : T ∈ reps (swExec gs w)) :
    ∃ k S, k ≤ gs.countP isBin ∧ Live T k S ∧ ∀ a ∈ S, a ∈ reps w := by
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, by simp, ⟨rfl, hT⟩, by simpa [swExec] using found⟩
  | cons g gs ih =>
    obtain ⟨k, S, lim, h, sub⟩ := ih (w ++ [swGate w g]) found
    have sub' : ∀ a ∈ S, a ∈ reps w ++ [(swGate w g).2] := by simpa [reps] using sub
    obtain ⟨l, V, cost, hl, raw⟩ := pull_live h (swGate_priced w g) sub'
    refine ⟨l, V, ?_, hl, raw⟩
    rw [List.countP_cons]
    cases e : isBin g <;> simp [e] at cost ⊢ <;> omega
def invW (a : Wire) : Wire := fun r => !(a r)
def comb2 (isOr : Bool) (a b : Wire) : Wire :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb4 (d : Nat) (a b : Wire) : Wire :=
  match d with
  | 0 => comb2 false a b
  | 1 => comb2 true a b
  | 2 => comb2 false a (invW b)
  | _ => comb2 false (invW a) b
def Constant (a : Wire) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def wcost (a : Wire) : Nat := by classical exact if Constant a then 1 else 0
noncomputable def wmass (xs : List Wire) : Nat := (xs.map wcost).sum
def Avail (pool : List Wire) (v : Wire) : Prop := v ∈ pool ∨ Constant v ∨ invW v ∈ pool
def Supply (pool xs : List Wire) : Prop := ∀ a ∈ xs, Avail pool a
def Reach (roots : List Wire) : Nat → List Wire → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List Wire) (a b : Wire),
      Reach roots p bank ∧ Avail bank a ∧ Avail bank b ∧ c = comb2 op a b :: bank
def kept {α : Type} (save : Bool) (x : α) (xs : List α) : List α := if save then x :: xs else xs
def Run (goal : Wire) : Nat → List Wire → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire) (rest : List Wire),
      op < 4 ∧ (a :: b :: rest).Perm zs ∧ Run goal s (comb4 op a b :: kept ka a (kept kb b rest))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma invW_inv (a : Wire) : invW (invW a) = a := by funext r; simp [invW]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma invW_const {a : Wire} (h : Constant a) : Constant (invW a) := by
  obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma wcost_inv (a : Wire) : wcost (invW a) = wcost a := by
  have h : Constant (invW a) ↔ Constant a := ⟨fun hc => invW_inv a ▸ invW_const hc, invW_const⟩
  by_cases hc : Constant a
  · simp [wcost, hc, h.mpr hc]
  · simp [wcost, hc, mt h.mp hc]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma avail_inv {bank : List Wire} {a : Wire} (h : Avail bank a) : Avail bank (invW a) := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr (by rwa [invW_inv]))
  · exact Or.inr (Or.inl (invW_const h))
  · exact Or.inl h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma avail_cons {bank : List Wire} {v : Wire} (w : Wire) (h : Avail bank v) : Avail (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (List.mem_cons_of_mem _))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma from_const (op : Bool) {a b : Wire} {bank : List Wire} (h : Constant a ∨ Constant b)
    (ha : Avail bank a) (hb : Avail bank b) : Avail bank (comb2 op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;> cases op <;> cases v
  · exact Or.inr (Or.inl ⟨false, funext fun _ => by simp [comb2]⟩)
  · simpa [comb2] using hb
  · simpa [comb2] using hb
  · exact Or.inr (Or.inl ⟨true, funext fun _ => by simp [comb2]⟩)
  · exact Or.inr (Or.inl ⟨false, funext fun _ => by simp [comb2]⟩)
  · simpa [comb2] using ha
  · simpa [comb2] using ha
  · exact Or.inr (Or.inl ⟨true, funext fun _ => by simp [comb2]⟩)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma both_const (op : Bool) {a b : Wire} (ha : Constant a) (hb : Constant b) :
    Constant (comb2 op a b) := by
  obtain ⟨v, rfl⟩ := ha; obtain ⟨w, rfl⟩ := hb; cases op <;> exact ⟨_, rfl⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma extend_comb (roots : List Wire) {p bank a b} (d : Nat) (hd : d < 4)
    (hp : Reach roots p bank) (ha : Avail bank a) (hb : Avail bank b) :
    ∃ q next, Reach roots q next ∧ Avail next (comb4 d a b) ∧
      (∀ v, Avail bank v → Avail next v) ∧ q + wcost a + wcost b ≤ p + 1 + wcost (comb4 d a b) := by
  have hprep : ∃ op x y, comb4 d a b = comb2 op x y ∧ Avail bank x ∧ Avail bank y ∧
      wcost x = wcost a ∧ wcost y = wcost b := by
    interval_cases d
    · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
    · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
    · exact ⟨false, a, invW b, rfl, ha, avail_inv hb, rfl, wcost_inv b⟩
    · exact ⟨false, invW a, b, rfl, avail_inv ha, hb, wcost_inv a, rfl⟩
  obtain ⟨op, x, y, eq, hx, hy, cx, cy⟩ := hprep
  rw [eq, ← cx, ← cy]
  classical
  by_cases c : Constant x ∨ Constant y
  · refine ⟨p, bank, hp, from_const op c hx hy, fun _ h => h, ?_⟩
    by_cases hcx : Constant x <;> by_cases hcy : Constant y
    · simp [wcost, hcx, hcy, both_const op hcx hcy]
    · simp [wcost, hcx, hcy]
    · simp [wcost, hcx, hcy]
    · exact (c.elim hcx hcy).elim
  · have hcx : ¬Constant x := fun h => c (Or.inl h)
    have hcy : ¬Constant y := fun h => c (Or.inr h)
    exact ⟨p + 1, _, ⟨op, bank, x, y, hp, hx, hy, rfl⟩, Or.inl (by simp),
      fun _ h => avail_cons _ h, by simp [wcost, hcx, hcy]⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma wmass_kept (a : Wire) (xs : List Wire) (k : Bool) : wmass xs ≤ wmass (kept k a xs) := by
  cases k <;> simp [kept, wmass]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma contraction {goal : Wire} (nc : ¬Constant goal) {s ws} (h : Run goal s ws)
    (roots : List Wire) {p bank} (hp : Reach roots p bank) (hs : Supply bank ws) :
    ∃ q next, Reach roots q next ∧ Avail next goal ∧ q + wmass ws ≤ p + s := by
  classical
  induction s generalizing ws p bank with
  | zero =>
    have hmem : goal ∈ ws := h.mem_iff.mp (by simp)
    have hlen : wmass ws = wcost goal := by
      have := (h.map wcost).sum_eq
      simpa [wmass] using this.symm
    exact ⟨p, bank, hp, hs goal hmem, by simp [hlen, wcost, nc]⟩
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, hd, perm, tail⟩ := h
    have hsa : Avail bank a := hs a (perm.mem_iff.mp (by simp))
    have hsb : Avail bank b := hs b (perm.mem_iff.mp (by simp))
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp hsa hsb
    have ht : Supply T (comb4 op a b :: kept ka a (kept kb b rest)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hz
      · apply inc; apply hs; apply perm.mem_iff.mp
        cases ka <;> cases kb <;> simp [kept] at hv ⊢ <;> tauto
    obtain ⟨q, W, hW, hv, hl⟩ := ih tail hT ht
    have hm1 := wmass_kept a (kept kb b rest) ka
    have hm2 := wmass_kept b rest kb
    have hp_eq : wmass ws = wcost a + wcost b + wmass rest := by
      have := (perm.map wcost).sum_eq
      simpa [wmass, Nat.add_assoc] using this.symm
    have hcons : wmass (comb4 op a b :: kept ka a (kept kb b rest)) =
        wcost (comb4 op a b) + wmass (kept ka a (kept kb b rest)) := rfl
    rw [hcons] at hl
    exact ⟨q, W, hW, hv, by omega⟩
def restrictW (f : Row → Row) (a : Wire) : Wire := fun r => a (f r)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma restrict_run (f : Row → Row) {goal s ws} (h : Run goal s ws) :
    Run (restrictW f goal) s (ws.map (restrictW f)) := by
  induction s generalizing ws with
  | zero => exact h.map _
  | succ s ih =>
    obtain ⟨op, ka, kb, a, b, rest, hd, perm, tail⟩ := h
    have htail := ih tail
    have hk : ∀ (k : Bool) (x : Wire) (l : List Wire),
        (kept k x l).map (restrictW f) = kept k (restrictW f x) (l.map (restrictW f)) := by
      intro k x l; cases k <;> rfl
    have hc : restrictW f (comb4 op a b) = comb4 op (restrictW f a) (restrictW f b) := by
      funext r; rcases op with _ | _ | _ | op <;> rfl
    simp only [List.map_cons, hk, hc] at htail
    exact ⟨op, ka, kb, restrictW f a, restrictW f b, rest.map (restrictW f), hd,
      by simpa using perm.map (restrictW f), htail⟩
def obs (a : Nat) : Wire := fun r => a.testBit r.val
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma obs_bin (d a b : Nat) : obs (bin d a b) = comb4 d (obs a) (obs b) := by
  funext r
  simp only [obs, testBit_bin, comb4, comb2, invW]
  rcases d with _ | _ | _ | d <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma kept_nodup {α : Type} (c : Bool) (x : α) (l : List α) (hl : l.Nodup) (hx : x ∉ l) :
    (kept c x l).Nodup := by
  cases c <;> simp [kept, hl, hx]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma live_to_run {T k S} (h : Live T k S) (v : List Nat) (nd : v.Nodup) (eqv : v.toFinset = S) :
    Run (obs T) k (v.map obs) := by
  classical
  induction k generalizing S v with
  | zero =>
    obtain ⟨rfl, _⟩ := h
    have hp : [T].Perm v := List.perm_of_nodup_nodup_toFinset_eq (by simp) nd (by simp [eqv])
    exact hp.map obs
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, fresh, tail⟩ := h
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tl := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm : mid.Nodup := kept_nodup kb b rest hr br
    have am : a ∉ mid := by cases hkb : kb <;> simp [mid, kept, hkb, hab, ar]
    have ntl : tl.Nodup := kept_nodup ka a mid bm am
    have htl : tl.toFinset = U := by
      have kf (c : Bool) (x : Nat) (l : List Nat) : (kept c x l).toFinset = if c then insert x l.toFinset else l.toFinset := by
        cases c <;> simp [kept]
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kf, kf, er]
      ext j
      by_cases ha' : a ∈ U <;> by_cases hb' : b ∈ U <;> by_cases ja : j = a <;> by_cases jb : j = b <;>
        simp_all [ka, kb]
    have hf : bin d a b ∉ tl := fun hm =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (htl ▸ List.mem_toFinset.mpr hm)))
    have prog := ih tail (bin d a b :: tl) (List.nodup_cons.mpr ⟨hf, ntl⟩) (by simp [htl])
    have hk : ∀ (c : Bool) (x : Nat) (l : List Nat), (kept c x l).map obs = kept c (obs x) (l.map obs) := by
      intro c x l; cases c <;> rfl
    change Run (obs T) k ((bin d a b :: kept ka a (kept kb b rest)).map obs) at prog
    rw [List.map_cons, hk, hk, obs_bin] at prog
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab, ar, br, hr]) nd
      ext j
      by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all
    exact ⟨d, ka, kb, obs a, obs b, rest.map obs, hd, by simpa using perm.map obs, prog⟩
def normPack (f : Wire) : Nat :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => f r != f 0))).cast List.length_ofFn).toNat
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testBit_normPack (f : Wire) (r : Nat) :
    (normPack f).testBit r = if h : r < 256 then (f ⟨r, h⟩ != f 0) else false := by
  change ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => f r != f 0))).cast List.length_ofFn).getLsbD r = _
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : r < 256 <;> simp [h]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma normPack_eq_of_obs {a : Nat} (ha : a < 2^256) (h0 : a.testBit 0 = false) :
    normPack (obs a) = a := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack]
  by_cases hr : r < 256
  · simp [hr, obs, h0]
  · simp only [hr, dite_false]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))).symm
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma normPack_inv (f : Wire) : normPack (invW f) = normPack f := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack, testBit_normPack]
  by_cases hr : r < 256
  · simp only [hr, dite_true, invW]
    cases f ⟨r, hr⟩ <;> cases f 0 <;> rfl
  · simp [hr]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma normPack_const {f : Wire} (h : Constant f) : normPack f = 0 := by
  obtain ⟨b, rfl⟩ := h
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack]
  by_cases hr : r < 256 <;> simp [hr]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma normPack_comb2 (op : Bool) (a b : Wire) :
    ∃ d < 4, normPack (comb2 op a b) = bin d (normPack a) (normPack b) := by
  refine ⟨opIdx (if op then !(a 0) else a 0) (if op then !(b 0) else b 0), opIdx_lt _ _, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro r
  rw [testBit_normPack, testBit_bin, testBit_normPack, testBit_normPack]
  by_cases hr : r < 256
  · simp only [hr, dite_true]
    cases op <;> cases ha0 : a 0 <;> cases hb0 : b 0 <;>
      cases har : a ⟨r, hr⟩ <;> cases hbr : b ⟨r, hr⟩ <;>
      simp [comb2, opIdx, ha0, hb0, har, hbr]
  · simp only [hr, dite_false]
    rcases opIdx _ _ with _ | _ | _ | d <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma avail_normPack {bank : List Wire} {v : Wire} (h : Avail bank v) :
    normPack v = 0 ∨ normPack v ∈ bank.map normPack := by
  rcases h with hm | hc | hi
  · exact Or.inr (List.mem_map_of_mem hm)
  · exact Or.inl (normPack_const hc)
  · exact Or.inr (by rw [← normPack_inv v]; exact List.mem_map_of_mem hi)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma reach_to_live_sub {roots : List Wire} {p bank} (h : Reach roots p bank)
    {T k S} (run : Live T k S) (sub : ∀ a ∈ S, a ∈ bank.map normPack) :
    ∃ l V, l ≤ p + k ∧ Live T l V ∧ ∀ a ∈ V, a ∈ roots.map normPack := by
  induction p generalizing bank k S with
  | zero =>
    rcases h with rfl
    exact ⟨k, S, by omega, run, sub⟩
  | succ p ih =>
    obtain ⟨op, prev, a, b, hr, ha, hb, rfl⟩ := h
    obtain ⟨d, hd, eq⟩ := normPack_comb2 op a b
    let w := prev.map (fun f => (false, normPack f))
    have hreps : reps w = prev.map normPack := by simp [w, reps, List.map_map, Function.comp_def]
    have hp : priced w true (normPack (comb2 op a b)) := by
      rw [eq]
      exact made_priced w d (false, normPack a) (false, normPack b) hd
        (by simpa [simple, hreps] using avail_normPack ha)
        (by simpa [simple, hreps] using avail_normPack hb)
    have hsub' : ∀ x ∈ S, x ∈ reps w ++ [normPack (comb2 op a b)] := by
      intro x hx
      rcases List.mem_cons.mp (sub x hx) with rfl | hm
      · simp
      · simp [hreps, hm]
    obtain ⟨k', S', hk', run', sub'⟩ := pull_live run hp hsub'
    obtain ⟨l, V, hl, run'', sub''⟩ := ih hr run' (by simpa [hreps] using sub')
    simp only [Bool.toNat_true] at hk'
    exact ⟨l, V, by omega, run'', sub''⟩
def Lower (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, Reach (roots.map obs) p bank → Avail bank (obs T) → L ≤ p
def Impossible (T : Nat) (cap : Nat) (S : Finset Nat) : Prop :=
  ∀ k ≤ cap, ¬Live T k S
def Essential (T : Nat) (roots : List Nat) (a : Nat) : Prop :=
  ∃ r s : Row, T.testBit r.val ≠ T.testBit s.val ∧ ∀ v ∈ roots, v ≠ a → v.testBit r.val = v.testBit s.val
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma raw_required {T k S} (h : Live T k S) (roots : List Nat) (a : Nat)
    (sub : ∀ v ∈ S, v ∈ roots) (he : Essential T roots a) : a ∈ S := by
  obtain ⟨r, s, hd, hiso⟩ := he
  obtain ⟨v, hv, hvd⟩ := live_sep h hd
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact (hvd (hiso v (sub v hv) veq)).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma lower_of_impossible {roots : List Nat} {T L : Nat}
    (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (hR : ∀ a ∈ roots, a < 2^256 ∧ a.testBit 0 = false)
    (ess : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible T L roots.toFinset) : Lower roots T (L + 1) := by
  intro p bank hr ha
  have hnormT : normPack (obs T) = T := normPack_eq_of_obs hTlt hTb0
  have hnz : normPack (obs T) ≠ 0 := by rwa [hnormT]
  have hm : T ∈ bank.map normPack := by
    have h1 := (avail_normPack ha).resolve_left hnz
    rwa [hnormT] at h1
  obtain ⟨k, S, hk, run, sub⟩ := reach_to_live_sub hr (T := T) (k := 0) (S := {T}) ⟨rfl, hT0⟩ (by simpa using hm)
  have hmap : (roots.map obs).map normPack = roots := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id roots]
    apply List.map_congr_left
    intro a ha'
    exact normPack_eq_of_obs (hR a ha').1 (hR a ha').2
  rw [hmap] at sub
  have heq : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    exact ⟨fun ha' => raw_required run roots a sub (ess a ha'), sub a⟩
  by_contra! small
  exact noRun k (by omega) (heq.symm ▸ run)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma obs_not_const {T : Nat} (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false) :
    ¬Constant (obs T) := by
  intro hc
  have h := normPack_const hc
  rw [normPack_eq_of_obs hTlt hTb0] at h
  exact hT0 h
def Slice (raw : List Nat) (T d : Nat) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Nat),
    (∀ r : Row, d.testBit (f r).val = true) ∧
    (∀ a ∈ raw, Avail (roots.map obs) (restrictW f (obs a))) ∧
    ¬Constant (restrictW f (obs T)) ∧
    ∀ p bank, Reach (roots.map obs) p bank → Avail bank (restrictW f (obs T)) → L ≤ p
def isConstM (d a : Nat) : Bool := (a &&& d == 0) || (a &&& d == d)
def availM (d : Nat) (pm : List Nat) (a : Nat) : Bool :=
  let m := a &&& d
  m == 0 || m == d || pm.contains m || pm.contains (d ^^^ m)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma masked_eq_obs {f : Row → Row} {d a b : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = (b &&& d)) : restrictW f (obs a) = restrictW f (obs b) := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma masked_zero_obs {f : Row → Row} {d a : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = 0) : restrictW f (obs a) = fun _ => false := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma masked_one_obs {f : Row → Row} {d a : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = d) : restrictW f (obs a) = fun _ => true := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simpa [restrictW, obs, Nat.testBit_and, dom r] using h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma masked_comp_obs {f : Row → Row} {d a b : Nat} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (eq : (a &&& d) = (d ^^^ (b &&& d))) : restrictW f (obs a) = invW (restrictW f (obs b)) := by
  funext r
  have h := congrArg (fun x => x.testBit (f r).val) eq
  simp only [Nat.testBit_and, Nat.testBit_xor, dom r, Bool.and_true] at h
  simp only [restrictW, obs, invW, h]
  cases b.testBit (f r).val <;> rfl
def poolSupply (f : Row → Row) (bank : List Wire) (pool : List Nat) : Prop :=
  ∀ a ∈ pool, Avail bank (restrictW f (obs a))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma availM_sound {f : Row → Row} {d a : Nat} {bank : List Wire} {pool : List Nat}
    (dom : ∀ r : Row, d.testBit (f r).val = true)
    (hs : poolSupply f bank pool)
    (ok : availM d (pool.map (· &&& d)) a = true) :
    Avail bank (restrictW f (obs a)) := by
  simp only [availM, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq, List.mem_map] at ok
  rcases ok with ((h0 | h1) | ⟨v, hv, he⟩) | ⟨v, hv, he⟩
  · exact Or.inr (Or.inl ⟨false, masked_zero_obs dom h0⟩)
  · exact Or.inr (Or.inl ⟨true, masked_one_obs dom h1⟩)
  · exact (masked_eq_obs dom he.symm) ▸ hs v hv
  · have hinv := avail_inv (hs v hv)
    have hcomp : restrictW f (obs a) = invW (restrictW f (obs v)) := by
      have hx : (a &&& d) = d ^^^ (v &&& d) := by
        have := congrArg (d ^^^ ·) he
        simpa [Nat.xor_assoc, Nat.xor_comm, Nat.xor_self] using this.symm
      exact masked_comp_obs dom hx
    exact hcomp ▸ hinv
abbrev Choice := Nat × Nat × Nat
def choiceVal (c : Choice) : Nat := bin c.1 c.2.1 c.2.2
def choiceOK (d : Nat) (pm : List Nat) (c : Choice) : Bool :=
  decide (c.1 < 4) && availM d pm c.2.1 && availM d pm c.2.2
def makePool (d : Nat) (pool : List Nat) : List Choice → Option (List Nat)
  | [] => some pool
  | c :: cs => if choiceOK d (pool.map (· &&& d)) c then makePool d (choiceVal c :: pool) cs else none
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma pay_choice {f : Row → Row} {d : Nat} {roots bank q} {pool : List Nat}
    (dom : ∀ r : Row, d.testBit (f r).val = true)
    (hp : Reach roots q bank) (hs : poolSupply f bank pool)
    (c : Choice) (valid : choiceOK d (pool.map (· &&& d)) c = true) :
    ∃ next, Reach roots (q + 1) next ∧ poolSupply f next (choiceVal c :: pool) := by
  simp only [choiceOK, Bool.and_eq_true, decide_eq_true_eq] at valid
  have ha := availM_sound dom hs valid.1.2
  have hb := availM_sound dom hs valid.2
  have hprep : ∃ op x y, comb4 c.1 (restrictW f (obs c.2.1)) (restrictW f (obs c.2.2)) = comb2 op x y ∧
      Avail bank x ∧ Avail bank y := by
    have hd := valid.1.1
    interval_cases c.1
    · exact ⟨false, _, _, rfl, ha, hb⟩
    · exact ⟨true, _, _, rfl, ha, hb⟩
    · exact ⟨false, _, _, rfl, ha, avail_inv hb⟩
    · exact ⟨false, _, _, rfl, avail_inv ha, hb⟩
  obtain ⟨op, x, y, eq, hx, hy⟩ := hprep
  refine ⟨comb2 op x y :: bank, ⟨op, bank, x, y, hp, hx, hy, rfl⟩, fun v hv => ?_⟩
  rcases List.mem_cons.mp hv with rfl | hv
  · have hcv : restrictW f (obs (choiceVal c)) = comb2 op x y := by
      rw [← eq]; funext r; simp only [choiceVal, restrictW, obs, testBit_bin, comb4, comb2, invW]
      rcases c.1 with _ | _ | _ | d' <;> rfl
    exact hcv ▸ Or.inl (by simp)
  · exact avail_cons _ (hs v hv)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma makePool_sound {d : Nat} {f : Row → Row} (dom : ∀ r : Row, d.testBit (f r).val = true)
    {roots bank q pool} (hp : Reach roots q bank) (hs : poolSupply f bank pool)
    (cs : List Choice) {res} (ok : makePool d pool cs = some res) :
    ∃ next, Reach roots (q + cs.length) next ∧ poolSupply f next res := by
  induction cs generalizing bank q pool with
  | nil => cases ok; exact ⟨bank, hp, hs⟩
  | cons c cs ih =>
    simp only [makePool] at ok
    split at ok
    next h =>
      obtain ⟨next, hr, sh⟩ := pay_choice dom hp hs c h
      obtain ⟨out, hr', sh'⟩ := ih hr sh ok
      exact ⟨out, by simpa [Nat.add_assoc, Nat.add_comm 1] using hr', sh'⟩
    next => contradiction
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_constM {d : Nat} {f : Row → Row} (dom : ∀ r : Row, d.testBit (f r).val = true)
    (ws : List Nat) : ws.countP (isConstM d) ≤ wmass ((ws.map obs).map (restrictW f)) := by
  classical
  induction ws with
  | nil => simp [wmass]
  | cons a ws ih =>
    simp only [List.countP_cons, List.map_cons, wmass, List.sum_cons] at ih ⊢
    cases h : isConstM d a
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      exact ih.trans (Nat.le_add_left _ _)
    · have hc : Constant (restrictW f (obs a)) := by
        simp only [isConstM, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with h0 | h1
        · exact ⟨false, masked_zero_obs dom h0⟩
        · exact ⟨true, masked_one_obs dom h1⟩
      simp only [ite_true, wcost, hc]
      omega
structure BoundPool where
  dom : Nat
  lb : Nat
  paid : Nat
  wires : List Nat
  pm : List Nat
def ValidPool (_raw : List Nat) (T : Nat) (c : BoundPool) : Prop :=
  c.pm = c.wires.map (· &&& c.dom) ∧
  ∃ (f : Row → Row) (roots : List Nat) (bank : List Wire),
    (∀ r : Row, c.dom.testBit (f r).val = true) ∧ ¬Constant (restrictW f (obs T)) ∧
    (∀ q ws, Reach (roots.map obs) q ws → Avail ws (restrictW f (obs T)) → c.lb ≤ q) ∧
    Reach (roots.map obs) c.paid bank ∧ poolSupply f bank c.wires
def materialize (raw : List Nat) (cs : List Choice) (d lb : Nat) : Option BoundPool :=
  (makePool d raw cs).map fun pool => ⟨d, lb, cs.length, pool, pool.map (· &&& d)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma materialize_sound {raw T d L cs c} (sl : Slice raw T d L)
    (h : materialize raw cs d L = some c) : ValidPool raw T c := by
  unfold materialize at h
  cases he : makePool d raw cs with
  | none => simp [he] at h
  | some pool =>
    simp only [he, Option.map_some, Option.some.injEq] at h
    subst c
    obtain ⟨f, roots, dom, base, nc, lo⟩ := sl
    obtain ⟨bank, hr, hs⟩ := makePool_sound dom (show Reach (roots.map obs) 0 (roots.map obs) from rfl) base cs he
    exact ⟨rfl, f, roots, bank, dom, nc, lo, by simpa using hr, hs⟩
def scalarPoolCut (c : BoundPool) (k : Nat) (rest : List Nat) (op : Choice) : Bool :=
  let z := choiceVal op
  let extra := !(availM c.dom c.pm z)
  decide (k + c.paid + extra.toNat < c.lb + (z :: rest).countP (isConstM c.dom)) &&
    rest.all (availM c.dom c.pm) && (!extra || choiceOK c.dom c.pm op)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma scalarPoolCut_sound {raw T c} (valid : ValidPool raw T c) {k rest op}
    (nd : (choiceVal op :: rest).Nodup) (cut : scalarPoolCut c k rest op = true) :
    Impossible T k (choiceVal op :: rest).toFinset := by
  obtain ⟨hpm, f, roots, bank, dom, nc, lo, hp, hs⟩ := valid
  simp only [scalarPoolCut, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at cut
  intro t ht run
  have finish (n : Nat) (out : List Wire) (hr : Reach (roots.map obs) n out)
      (hsup : poolSupply f out (choiceVal op :: rest))
      (hle : n = c.paid + (!(availM c.dom c.pm (choiceVal op))).toNat) : False := by
    have hcov : Supply out (((choiceVal op :: rest).map obs).map (restrictW f)) := by
      intro v hv
      obtain ⟨_, hm, rfl⟩ := List.mem_map.mp hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      exact hsup a ha
    obtain ⟨q, next, hq, hav, hbound⟩ :=
      contraction nc (restrict_run f (live_to_run run (choiceVal op :: rest) nd rfl)) (roots.map obs) hr hcov
    have hlo := lo q next hq hav
    have hcm := count_constM dom (choiceVal op :: rest)
    have hineq := cut.1.1
    omega
  cases hav : availM c.dom c.pm (choiceVal op) with
  | true =>
    apply finish c.paid bank hp _ (by simp [hav])
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact availM_sound dom hs (hpm ▸ hav)
    · exact availM_sound dom hs (hpm ▸ cut.1.2 a ha)
  | false =>
    have hok : choiceOK c.dom (c.wires.map (· &&& c.dom)) op = true := by
      have h2 := cut.2
      simp only [hav, Bool.not_false, Bool.not_true, Bool.false_eq_true, false_or] at h2
      exact hpm ▸ h2
    obtain ⟨out, hr, hc⟩ := pay_choice dom hp hs op hok
    apply finish (c.paid + 1) out hr _ (by simp [hav])
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hc (choiceVal op) (by simp)
    · have hpt : poolSupply f out c.wires := fun v hv => hc v (List.mem_cons_of_mem _ hv)
      exact availM_sound dom hpt (hpm ▸ cut.1.2 a ha)
def fixRow (z o : Nat) (r : Row) : Row :=
  ⟨((r.val &&& (255 ^^^ z)) ||| o) % 256, Nat.mod_lt _ (by decide)⟩
def renameW (f : Row → Row) (a : Nat) : Nat :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).toNat
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testBit_renameW (f : Row → Row) (a : Nat) (r : Row) :
    (renameW f a).testBit r.val = a.testBit (f r).val := by
  change ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).getLsbD r.val = _
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma renameW_lt (f : Row → Row) (a : Nat) : renameW f a < 2^256 :=
  ((BitVec.ofBoolListLE (List.ofFn (fun r : Row => a.testBit (f r).val))).cast List.length_ofFn).isLt
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma obs_renameW (f : Row → Row) (a : Nat) : obs (renameW f a) = restrictW f (obs a) := by
  funext r; exact testBit_renameW f a r
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma renameW_bin (f : Row → Row) (d a b : Nat) :
    renameW f (bin d a b) = bin d (renameW f a) (renameW f b) := by
  apply Nat.eq_of_testBit_eq
  intro r
  by_cases hr : r < 256
  · rw [testBit_renameW f _ ⟨r, hr⟩, testBit_bin, testBit_bin, testBit_renameW f _ ⟨r, hr⟩, testBit_renameW f _ ⟨r, hr⟩]
  · have hlt (x : Nat) : (renameW f x).testBit r = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt f x) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hlt, testBit_bin, hlt, hlt]
    rcases d with _ | _ | _ | d <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma renameW_zero (f : Row → Row) : renameW f 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 256
  · simpa using testBit_renameW f 0 ⟨r, hr⟩
  · rw [Nat.zero_testBit]
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt f 0) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 256 ≤ r)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma renameW_inj (f : Row → Row) (onto : Function.Surjective f) {a b : Nat}
    (ha : a < 2^256) (hb : b < 2^256) (eq : renameW f a = renameW f b) : a = b := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 256
  · obtain ⟨q, hq⟩ := onto ⟨r, hr⟩
    have h := congrArg (fun x => x.testBit q.val) eq
    rw [testBit_renameW, testBit_renameW, hq] at h
    exact h
  · have hge : 256 ≤ r := by omega
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) hge)),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) hge))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma live_renameW {T k S} (h : Live T k S) (hS : ∀ a ∈ S, a < 2^256) (f : Row → Row)
    (onto : Function.Surjective f) : Live (renameW f T) k (S.image (renameW f)) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hT⟩ := h
    have hTlt : T < 2^256 := hS T (by simp)
    refine ⟨by simp, fun hz => hT (renameW_inj f onto hTlt (by decide) (hz.trans (renameW_zero f).symm))⟩
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, fresh, tail⟩ := h
    have halt : a < 2^256 := hS a (by simp)
    have hblt : b < 2^256 := hS b (by simp)
    have hUlt : ∀ x ∈ U, x < 2^256 := fun x hx => hS x (by simp [hx])
    have hzlt : bin d a b < 2^256 := bin_lt d a b halt hblt
    have htail_lt : ∀ x ∈ insert (bin d a b) U, x < 2^256 := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx; exact hzlt; exact hUlt x hx
    have nr := ih tail htail_lt
    simp only [Finset.image_insert, renameW_bin] at nr ⊢
    refine ⟨U.image (renameW f), renameW f a, renameW f b, d, hd, rfl,
      fun hz => ha (renameW_inj f onto halt (by decide) (hz.trans (renameW_zero f).symm)),
      fun hz => hb (renameW_inj f onto hblt (by decide) (hz.trans (renameW_zero f).symm)),
      fun heq => hab (renameW_inj f onto halt hblt heq), ?_, nr⟩
    intro hm
    rw [← renameW_bin] at hm
    rcases Finset.mem_insert.mp hm with heq | hm
    · exact fresh (by rw [renameW_inj f onto hzlt halt heq]; simp)
    rcases Finset.mem_insert.mp hm with heq | hm
    · exact fresh (by rw [renameW_inj f onto hzlt hblt heq]; simp)
    obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hm
    exact fresh (by rw [renameW_inj f onto hzlt (hUlt x hx) heq.symm]; simp [hx])
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma wmass_append (a b : List Wire) : wmass (a ++ b) = wmass a + wmass b := by simp [wmass]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma wmass_consts (xs : List Wire) (hc : ∀ x ∈ xs, Constant x) : wmass xs = xs.length := by
  classical
  induction xs with
  | nil => simp [wmass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [wmass, List.map_cons, List.sum_cons, List.length_cons, wcost, ha, ite_true]
    have := ih (fun x hx => hc x (by simp [hx]))
    simp only [wmass] at this
    omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma lower_slice {roots other : List Nat} {T G : Nat}
    (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (hR : ∀ a ∈ roots, a < 2^256 ∧ a.testBit 0 = false)
    (hG0 : G ≠ 0) (hGlt : G < 2^256) (hGb0 : G.testBit 0 = false)
    (f : Row → Row) (eq : renameW f T = G)
    (covered : ∀ a ∈ roots, Avail (other.map obs) (restrictW f (obs a)))
    (singles : Finset Nat) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (restrictW f (obs a)))
    (L : Nat) (prior : Lower other G L) : Lower roots T (L + singles.card) := by
  classical
  intro p bank hr ha
  have hnormT : normPack (obs T) = T := normPack_eq_of_obs hTlt hTb0
  have hm : T ∈ bank.map normPack := by
    have h1 := (avail_normPack ha).resolve_left (by rwa [hnormT])
    rwa [hnormT] at h1
  obtain ⟨k, S, hk, run, sub⟩ := reach_to_live_sub hr (T := T) (k := 0) (S := {T}) ⟨rfl, hT0⟩ (by simpa using hm)
  have hmap : (roots.map obs).map normPack = roots := by
    rw [List.map_map]; conv_rhs => rw [← List.map_id roots]
    exact List.map_congr_left fun a ha' => normPack_eq_of_obs (hR a ha').1 (hR a ha').2
  rw [hmap] at sub
  have subS : singles ⊆ S := fun a hs => raw_required run roots a sub (necessary a hs)
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front, List.nodup_append]
    refine ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun a ha b hb he => ?_⟩
    subst b; exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset = S := by ext a; simp [front, Finset.union_sdiff_of_subset subS]
  have gc : restrictW f (obs T) = obs G := (obs_renameW f T).symm.trans (congrArg obs eq)
  have hsup : Supply (other.map obs) ((front.map obs).map (restrictW f)) := by
    intro v hv
    obtain ⟨_, hm', rfl⟩ := List.mem_map.mp hv
    obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hm'
    exact covered a (sub a (fe ▸ List.mem_toFinset.mpr ha'))
  obtain ⟨q, next, hq, hav, hbound⟩ :=
    contraction (gc ▸ obs_not_const hG0 hGlt hGb0) (restrict_run f (live_to_run run front nd fe))
      (other.map obs) (show Reach (other.map obs) 0 (other.map obs) from rfl) hsup
  have hlo := prior q next hq (gc ▸ hav)
  have hmass : singles.card ≤ wmass ((front.map obs).map (restrictW f)) := by
    simp only [front, List.map_append, wmass_append]
    let xs := (singles.toList.map obs).map (restrictW f)
    have hc : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_, hm', rfl⟩ := List.mem_map.mp hv
      obtain ⟨a, ha', rfl⟩ := List.mem_map.mp hm'
      exact constant a (Finset.mem_toList.mp ha')
    have hlen := wmass_consts xs hc
    simp only [xs, List.length_map, Finset.length_toList] at hlen
    change singles.card ≤ wmass xs + _
    rw [← hlen]
    exact Nat.le_add_right _ _
  have := hbound
  omega
def VAR (i : Nat) : Nat :=
  match i with
  | 0 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000
  | 5 => 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000
  | 6 => 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000
  | 7 => 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000
  | _ => 0
def ALL256 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def swapRow (i j : Nat) (r : Row) : Row :=
  let bi := r.val.testBit i
  let bj := r.val.testBit j
  if bi == bj then r
  else ⟨(r.val ^^^ (1 <<< i) ^^^ (1 <<< j)) % 256, Nat.mod_lt _ (by decide)⟩
def swapWord (i j : Nat) (w : Nat) : Nat :=
  let a := VAR i
  let b := VAR j
  let m10 := a ^^^ (a &&& b)
  let m01 := b ^^^ (a &&& b)
  let msame := ALL256 ^^^ (m10 ||| m01)
  let d := (1 <<< j) - (1 <<< i)
  (w &&& msame) ||| ((w &&& m10) <<< d) ||| ((w &&& m01) >>> d)
def permRow (swaps : List (Nat × Nat)) (r : Row) : Row :=
  swaps.foldl (fun x p => swapRow p.1 p.2 x) r
def permWord (swaps : List (Nat × Nat)) (w : Nat) : Nat :=
  swaps.foldr (fun p x => swapWord p.1 p.2 x) w
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swapRow_invol (i j : Nat) (hi : i < 8) (hj : j < 8) (r : Row) :
    swapRow i j (swapRow i j r) = r := by
  revert r
  interval_cases i <;> interval_cases j <;> decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swapWord_testBit (i j : Nat) (hij : i < j) (hj : j < 8) (w : Nat) (hw : w < 2^256) (r : Row) :
    (swapWord i j w).testBit r.val = w.testBit (swapRow i j r).val := by
  have hi : i < 8 := by omega
  have hspec : ∀ r : Row,
      let a := VAR i; let b := VAR j
      let m10 := a ^^^ (a &&& b); let m01 := b ^^^ (a &&& b); let msame := ALL256 ^^^ (m10 ||| m01)
      let d := (1 <<< j) - (1 <<< i)
      (msame.testBit r.val = true → (swapRow i j r).val = r.val ∧ (d ≤ r.val → m10.testBit (r.val - d) = false) ∧ m01.testBit (r.val + d) = false) ∧
      (msame.testBit r.val = false →
        (d ≤ r.val ∧ m10.testBit (r.val - d) = true ∧ (swapRow i j r).val = r.val - d ∧ m01.testBit (r.val + d) = false) ∨
        ((d ≤ r.val → m10.testBit (r.val - d) = false) ∧ m01.testBit (r.val + d) = true ∧ (swapRow i j r).val = r.val + d)) := by
    revert r; interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  have hr := hspec r
  simp only [swapWord, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.add_comm]
  cases hms : (ALL256 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j)))).testBit r.val with
  | true =>
    obtain ⟨heq, h10, h01⟩ := hr.1 hms
    rw [heq]
    by_cases hd : (1 <<< j) - (1 <<< i) ≤ r.val
    · simp [hd, h10 hd, h01]
    · simp [hd, h01]
  | false =>
    rcases hr.2 hms with ⟨hd, h10, heq, h01⟩ | ⟨h10, h01, heq⟩
    · simp [hd, h10, heq, h01]
    · by_cases hd : (1 <<< j) - (1 <<< i) ≤ r.val
      · simp [hd, h10 hd, h01, heq]
      · simp [hd, h01, heq]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swapWord_lt (i j : Nat) (hij : i < j) (hj : j < 8) (w : Nat) : swapWord i j w < 2^256 := by
  have hi : i < 8 := by omega
  have h1 : (ALL256 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j)))) < 2^256 := by
    interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  have h2 : ((VAR i ^^^ (VAR i &&& VAR j)) <<< ((1 <<< j) - (1 <<< i))) < 2^256 := by
    interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  have h3 : ((VAR j ^^^ (VAR i &&& VAR j)) >>> ((1 <<< j) - (1 <<< i))) < 2^256 := by
    interval_cases i <;> interval_cases j <;> (try omega) <;> decide +kernel
  unfold swapWord
  have e1 : (w &&& (ALL256 ^^^ (VAR i ^^^ (VAR i &&& VAR j) ||| (VAR j ^^^ (VAR i &&& VAR j))))) < 2^256 :=
    Nat.lt_of_le_of_lt Nat.and_le_right h1
  have e2 : ((w &&& (VAR i ^^^ (VAR i &&& VAR j))) <<< ((1 <<< j) - (1 <<< i))) < 2^256 := by
    have hle : (w &&& (VAR i ^^^ (VAR i &&& VAR j))) ≤ (VAR i ^^^ (VAR i &&& VAR j)) := Nat.and_le_right
    calc ((w &&& (VAR i ^^^ (VAR i &&& VAR j))) <<< ((1 <<< j) - (1 <<< i)))
        = (w &&& (VAR i ^^^ (VAR i &&& VAR j))) * 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.shiftLeft_eq _ _
      _ ≤ (VAR i ^^^ (VAR i &&& VAR j)) * 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.mul_le_mul_right _ hle
      _ = ((VAR i ^^^ (VAR i &&& VAR j)) <<< ((1 <<< j) - (1 <<< i))) := (Nat.shiftLeft_eq _ _).symm
      _ < 2^256 := h2
  have e3 : ((w &&& (VAR j ^^^ (VAR i &&& VAR j))) >>> ((1 <<< j) - (1 <<< i))) < 2^256 := by
    have hle : (w &&& (VAR j ^^^ (VAR i &&& VAR j))) ≤ (VAR j ^^^ (VAR i &&& VAR j)) := Nat.and_le_right
    calc ((w &&& (VAR j ^^^ (VAR i &&& VAR j))) >>> ((1 <<< j) - (1 <<< i)))
        = (w &&& (VAR j ^^^ (VAR i &&& VAR j))) / 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.shiftRight_eq_div_pow _ _
      _ ≤ (VAR j ^^^ (VAR i &&& VAR j)) / 2 ^ ((1 <<< j) - (1 <<< i)) := Nat.div_le_div_right hle
      _ = ((VAR j ^^^ (VAR i &&& VAR j)) >>> ((1 <<< j) - (1 <<< i))) := (Nat.shiftRight_eq_div_pow _ _).symm
      _ < 2^256 := h3
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow e1 e2) e3
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma swapWord_eq_renameW (i j : Nat) (hij : i < j) (hj : j < 8) (w : Nat) (hw : w < 2^256) :
    swapWord i j w = renameW (swapRow i j) w := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 256
  · rw [swapWord_testBit i j hij hj w hw ⟨r, hr⟩, ← testBit_renameW (swapRow i j) w ⟨r, hr⟩]
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (swapWord_lt i j hij hj w) (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))]
def swapsValid (swaps : List (Nat × Nat)) : Bool :=
  swaps.all fun p => decide (p.1 < p.2) && decide (p.2 < 8)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma permWord_eq_renameW (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true)
    (w : Nat) (hw : w < 2^256) : permWord swaps w = renameW (permRow swaps) w := by
  induction swaps generalizing w with
  | nil =>
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 256
    · exact (testBit_renameW (permRow []) w ⟨r, hr⟩).symm
    · rw [show permWord [] w = w from rfl,
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))]
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    have ihw := ih hv.2 w hw
    have hlt : permWord ps w < 2^256 := ihw ▸ renameW_lt _ w
    change swapWord p.1 p.2 (permWord ps w) = renameW (permRow (p :: ps)) w
    rw [swapWord_eq_renameW p.1 p.2 hv.1.1 hv.1.2 _ hlt, ihw]
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 256
    · rw [testBit_renameW _ _ ⟨r, hr⟩, testBit_renameW _ _ (swapRow p.1 p.2 ⟨r, hr⟩), testBit_renameW _ _ ⟨r, hr⟩]
      rfl
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega)))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma permRow_surj (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true) :
    Function.Surjective (permRow swaps) := by
  induction swaps with
  | nil => intro r; exact ⟨r, rfl⟩
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    intro r
    obtain ⟨q, hq⟩ := ih hv.2 r
    refine ⟨swapRow p.1 p.2 q, ?_⟩
    change permRow ps (swapRow p.1 p.2 (swapRow p.1 p.2 q)) = r
    rw [swapRow_invol p.1 p.2 (by omega) hv.1.2, hq]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma permRow_rev_cancel (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true) (r : Row) :
    permRow swaps.reverse (permRow swaps r) = r := by
  induction swaps generalizing r with
  | nil => rfl
  | cons p ps ih =>
    simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    have h1 : permRow (p :: ps).reverse (permRow (p :: ps) r) =
        swapRow p.1 p.2 (permRow ps.reverse (permRow ps (swapRow p.1 p.2 r))) := by
      simp [permRow, List.reverse_cons, List.foldl_append]
    rw [h1, ih hv.2, swapRow_invol p.1 p.2 (by omega) hv.1.2]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma rotate_impossible {T n : Nat} {ws : List Nat} (hi : Impossible T n ws.toFinset)
    (swaps : List (Nat × Nat)) (hv : swapsValid swaps = true)
    (hT : T < 2^256) (hfix : permWord swaps T = T)
    (hw : ∀ a ∈ ws, a < 2^256) :
    Impossible T n (ws.map (permWord swaps)).toFinset := by
  intro k hk run
  have hr : ∀ a ∈ (ws.map (permWord swaps)).toFinset, a < 2^256 := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    rw [permWord_eq_renameW swaps hv x (hw x hx)]
    exact renameW_lt _ x
  have hvr : swapsValid swaps.reverse = true := by
    simp only [swapsValid, List.all_reverse]; exact hv
  have hinv_row2 : ∀ r : Row, permRow swaps (permRow swaps.reverse r) = r := by
    intro r; simpa using permRow_rev_cancel swaps.reverse hvr r
  have hinv_word : ∀ x : Nat, x < 2^256 → renameW (permRow swaps.reverse) (permWord swaps x) = x := by
    intro x hx
    rw [permWord_eq_renameW swaps hv x hx]
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hrr : r < 256
    · rw [testBit_renameW _ _ ⟨r, hrr⟩, testBit_renameW, hinv_row2]
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))]
  have run' := live_renameW run hr (permRow swaps.reverse) (permRow_surj swaps.reverse hvr)
  have hT' : renameW (permRow swaps.reverse) T = T := by
    conv_lhs => rw [← hfix]
    exact hinv_word T hT
  have hS' : (ws.map (permWord swaps)).toFinset.image (renameW (permRow swaps.reverse)) = ws.toFinset := by
    ext a
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rwa [hinv_word x (hw x hx)]
    · intro ha
      exact ⟨permWord swaps a, ⟨a, ha, rfl⟩, hinv_word a (hw a ha)⟩
  rw [hT', hS'] at run'
  exact hi k hk run'
abbrev Decor := Nat × Nat × Nat
def dbin (d : Nat) (x y : Decor) : Decor := (bin d x.1 y.1, bin d x.2.1 y.2.1, bin d x.2.2 y.2.2)
def dsep (x : Decor) : Nat := x.2.1 ^^^ x.2.2
def projBits (rows : List Nat) (w : Nat) : Nat :=
  rows.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testBit_projBits (rows : List Nat) (w i : Nat) :
    (projBits rows w).testBit i = match rows[i]? with | none => false | some r => w.testBit r := by
  induction rows generalizing i with
  | nil => simp [projBits]
  | cons r rs ih =>
    simp only [projBits, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Nat.not_le.mpr (by decide : 0 < 1)]
      cases w.testBit r <;> rfl
    | succ i =>
      simp only [List.getElem?_cons_succ, Nat.le_add_left, decide_true, Bool.true_and, Nat.add_sub_cancel]
      have h0 : (if w.testBit r then (1 : Nat) else 0).testBit (i + 1) = false := by
        cases w.testBit r
        · simp
        · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ i + 1)))
      rw [h0, Bool.or_false]
      exact ih i
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma projBits_bin (rows : List Nat) (d a b : Nat) :
    projBits rows (bin d a b) = bin d (projBits rows a) (projBits rows b) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_projBits, testBit_bin, testBit_projBits, testBit_projBits]
  cases rows[i]? with
  | none => rcases d with _ | _ | _ | d <;> rfl
  | some r => exact testBit_bin d a b r
def faithful (pos neg : List Nat) (x : Decor) : Prop :=
  x.2.1 = projBits pos x.1 ∧ x.2.2 = projBits neg x.1
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma faithful_bin {pos neg x y} (d : Nat) (hx : faithful pos neg x) (hy : faithful pos neg y) :
    faithful pos neg (dbin d x y) :=
  ⟨by rw [dbin, hx.1, hy.1, projBits_bin], by rw [dbin, hx.2, hy.2, projBits_bin]⟩
def goodPairs (T : Nat) (pos neg : List Nat) : Prop :=
  pos.length = neg.length ∧ ∀ i < pos.length,
    T.testBit (pos.getD i 0) = true ∧ T.testBit (neg.getD i 0) = false
def fullMask (n : Nat) : Nat := (1 <<< n) - 1
abbrev Cov := Nat × Nat × Nat
def addCov (z : Nat) (c : Cov) : Cov :=
  (z ||| c.1, (z ^^^ (z &&& c.1)) ||| (c.2.1 ^^^ (c.2.1 &&& z)),
   (z &&& c.2.1) ||| (c.2.2 ^^^ (c.2.2 &&& z)))
def coverage (v : List Decor) : Cov := v.foldr (fun a c => addCov (dsep a) c) (0, 0, 0)
def takeOne (c : Cov) (a : Nat) : Nat := c.1 ^^^ (c.1 &&& (c.2.1 &&& a))
def takeTwo (c : Cov) (a b : Nat) : Nat :=
  c.1 ^^^ (c.1 &&& ((c.2.1 &&& (a ||| b)) ||| (c.2.2 &&& (a &&& b))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_one (c : Cov) (a : Nat) : takeOne (addCov a c) a = c.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [takeOne, addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases c.1.testBit i <;> cases c.2.1.testBit i <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_two (c : Cov) (a b : Nat) : takeTwo (addCov a (addCov b c)) a b = c.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [takeTwo, addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> cases c.1.testBit i <;>
    cases c.2.1.testBit i <;> cases c.2.2.testBit i <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma addCov_swap (c : Cov) (a b : Nat) : addCov a (addCov b c) = addCov b (addCov a c) := by
  apply Prod.ext
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [addCov, Nat.testBit_or]; cases a.testBit i <;> cases b.testBit i <;> rfl
  · apply Prod.ext <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
      simp only [addCov, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor] <;>
      cases a.testBit i <;> cases b.testBit i <;> cases c.1.testBit i <;>
      cases c.2.1.testBit i <;> cases c.2.2.testBit i <;> rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_perm {l r : List Decor} (h : l.Perm r) : coverage l = coverage r := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (addCov (dsep a)) ih
  | swap _ _ _ => exact addCov_swap _ _ _
  | trans _ _ h1 h2 => exact h1.trans h2
def delOne (ws : List Decor) (a : Decor) (k : Bool) : List Decor := if k then ws else ws.erase a
def delTwo (ws : List Decor) (a b : Decor) (ka kb : Bool) : List Decor := delOne (delOne ws a ka) b kb
def restCov (c : Cov) (a b : Nat) (ka kb : Bool) : Nat :=
  if ka then (if kb then c.1 else takeOne c b) else if kb then takeOne c a else takeTwo c a b
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_delOne {ws : List Decor} (a : Decor) (ha : a ∈ ws) (k : Bool) :
    (coverage (delOne ws a k)).1 = if k then (coverage ws).1 else takeOne (coverage ws) (dsep a) := by
  cases k
  · change (coverage (ws.erase a)).1 = _
    rw [cov_perm (List.perm_cons_erase ha)]
    exact (cov_one _ _).symm
  · rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_delTwo {ws : List Decor} (a b : Decor) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (ka kb : Bool) :
    (coverage (delTwo ws a b ka kb)).1 = restCov (coverage ws) (dsep a) (dsep b) ka kb := by
  cases ka <;> cases kb
  · have hbm : b ∈ ws.erase a := (List.mem_erase_of_ne ne.symm).mpr hb
    have hp : ws.Perm (a :: b :: (ws.erase a).erase b) :=
      (List.perm_cons_erase ha).trans (List.Perm.cons _ (List.perm_cons_erase hbm))
    change (coverage ((ws.erase a).erase b)).1 = takeTwo (coverage ws) _ _
    rw [cov_perm hp]
    exact (cov_two _ _ _).symm
  · exact cov_delOne a ha false
  · exact cov_delOne b hb false
  · rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_testBit (ws : List Decor) (i : Nat) :
    (coverage ws).1.testBit i = true ↔ ∃ x ∈ ws, (dsep x).testBit i = true := by
  induction ws with
  | nil => simp [coverage]
  | cons a ws ih =>
    change (dsep a ||| (coverage ws).1).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    simp
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma cov_required {T k pos neg} {ws : List Decor}
    (gp : goodPairs T pos neg) (hf : ∀ x ∈ ws, faithful pos neg x)
    (h : Live T k (ws.map Prod.fst).toFinset) :
    ((coverage ws).1 &&& fullMask pos.length) = fullMask pos.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  have hfm : (fullMask pos.length).testBit i = decide (i < pos.length) := by
    simp [fullMask, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < pos.length
  · have ⟨hp, hn⟩ := gp.2 i hi
    have hsep : T.testBit (pos.getD i 0) ≠ T.testBit (neg.getD i 0) := by rw [hp, hn]; decide
    obtain ⟨v, hv, hvd⟩ := live_sep h hsep
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have hfx := hf x hx
    have hpi : pos[i]? = some (pos.getD i 0) := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have hni : neg[i]? = some (neg.getD i 0) := by
      have hi' : i < neg.length := gp.1 ▸ hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    have hbit : (dsep x).testBit i = true := by
      simp only [dsep, Nat.testBit_xor, hfx.1, hfx.2, testBit_projBits, hpi, hni]
      have h12 : x.1.testBit (pos.getD i 0) ≠ x.1.testBit (neg.getD i 0) := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        exact hvd
      cases h1 : x.1.testBit (pos.getD i 0) <;> cases h2 : x.1.testBit (neg.getD i 0)
      · exact absurd (h1.trans h2.symm) h12
      · rfl
      · rfl
      · exact absurd (h1.trans h2.symm) h12
    have hc := (cov_testBit ws i).mpr ⟨x, hx, hbit⟩
    simp [hfm, hi, hc]
  · simp [hfm, hi]
def insertNat (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: insertNat a bs
def sortNats : List Nat → List Nat
  | [] => []
  | a :: bs => insertNat a (sortNats bs)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma insertNat_perm (a : Nat) (l : List Nat) : (insertNat a l).Perm (a :: l) := by
  induction l with
  | nil => exact .refl _
  | cons b bs ih =>
    by_cases h : a ≤ b
    · simp [insertNat, h]
    · exact by simpa [insertNat, h] using (List.Perm.cons b ih).trans (.swap a b bs)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma sortNats_perm (l : List Nat) : (sortNats l).Perm l := by
  induction l with
  | nil => exact .refl _
  | cons a bs ih => exact (insertNat_perm a (sortNats bs)).trans (.cons a ih)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma sortNats_toFinset (l : List Nat) : (sortNats l).toFinset = l.toFinset := by
  ext x; simpa only [List.mem_toFinset] using (sortNats_perm l).mem_iff
def childTwo (ws : List Nat) (a b d : Nat) (ka kb : Bool) : List Nat :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma erase_toFinset {l : List Nat} (nd : l.Nodup) (a : Nat) :
    (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp [nd.mem_erase_iff]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma enum_step {T cap : Nat} {ws : List Nat} (nd : ws.Nodup) (out : T ∉ ws)
    (stepOK : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d < 4, ∀ ka kb : Bool,
      a ≠ b → bin d a b ≠ 0 → bin d a b ∉ ws → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible T cap ws.toFinset := by
  classical
  intro k hk h
  cases k with
  | zero =>
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  | succ k =>
    obtain ⟨U, a, b, d, hd, he, _, _, hab, hf, tail⟩ := h
    have am : a ∈ ws := List.mem_toFinset.mp (he ▸ Finset.mem_insert_self a _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
    have fresh : bin d a b ∉ ws := fun hm => hf (he ▸ List.mem_toFinset.mpr hm)
    have hnz : bin d a b ≠ 0 := live_nonzero tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b from rfl, erase_toFinset (nd.erase _) b, erase_toFinset nd a]
    have kf (c : Bool) (x : Nat) (l : List Nat) : (kept c x l).toFinset = if c then insert x l.toFinset else l.toFinset := by
      cases c <;> simp [kept]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kf, kf, er, he]; ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j = a <;> by_cases jb : j = b <;> simp_all [ka, kb]
    have rn : rest.Nodup := (nd.erase _).erase _
    have ar : a ∉ rest := fun h => nd.not_mem_erase (List.mem_of_mem_erase h)
    have br : b ∉ rest := (nd.erase a).not_mem_erase
    have nk := kept_nodup kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept, ar, hab]
    have ndc : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr hm))),
        kept_nodup ka a _ nk ax⟩
    have eqc : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; simp [ke]
    have sc := live_size tail
    have hlen : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [← List.toFinset_card_of_nodup ndc, eqc]; omega
    exact stepOK a am b bm d hd ka kb hab hnz fresh hlen k (by omega) (eqc.symm ▸ tail)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma delOne_sub (ws : List Decor) (a : Decor) (k : Bool) : (delOne ws a k).Sublist ws := by
  cases k; exact List.erase_sublist; exact List.Sublist.refl _
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma delTwo_sub (ws : List Decor) (a b : Decor) (ka kb : Bool) : (delTwo ws a b ka kb).Sublist ws :=
  (delOne_sub _ _ _).trans (delOne_sub _ _ _)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma delTwo_len (ws : List Decor) (a b : Decor) (ka kb : Bool) (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) :
    (delTwo ws a b ka kb).length = ws.length - (if ka then 0 else 1) - (if kb then 0 else 1) := by
  have hm : b ∈ ws.erase a := (List.mem_erase_of_ne ne.symm).mpr hb
  cases ka <;> cases kb <;> simp [delTwo, delOne, List.length_erase_of_mem ha, List.length_erase_of_mem hb, List.length_erase_of_mem hm]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma unique_fst {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (eq : a.1 = b.1) : a = b := by
  induction ws with
  | nil => simp at ha
  | cons w ws ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (hn (eq ▸ List.mem_map_of_mem hb')).elim
    · exact (hn (eq.symm ▸ List.mem_map_of_mem ha')).elim
    · exact ih ht ha' hb'
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma delTwo_map_toFinset {ws : List Decor} (nd : (ws.map Prod.fst).Nodup) {a b : Decor}
    (ha : a ∈ ws) (hb : b ∈ ws) (ne : a.1 ≠ b.1) (d : Nat) (ka kb : Bool) :
    ((dbin d a b).1 :: (delTwo ws a b ka kb).map Prod.fst).toFinset =
      (childTwo (ws.map Prod.fst) a.1 b.1 d ka kb).toFinset := by
  have wn : ws.Nodup := nd.of_map
  have dn : (delOne ws a ka).Nodup := wn.sublist (delOne_sub ws a ka)
  have m1 (l : List Decor) (hl : l.Nodup) (x y : Decor) (c : Bool) :
      y ∈ delOne l x c ↔ y ∈ l ∧ (y ≠ x ∨ c = true) := by
    cases c <;> simp [delOne, hl.mem_erase_iff, and_comm]
  have km (v : Nat) : v ∈ (delTwo ws a b ka kb).map Prod.fst ↔
      v ∈ ws.map Prod.fst ∧ (v ≠ a.1 ∨ ka = true) ∧ (v ≠ b.1 ∨ kb = true) := by
    simp only [delTwo, List.mem_map, m1 _ wn, m1 _ dn]
    constructor
    · rintro ⟨w, ⟨⟨hw, h1⟩, h2⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, h1.imp (fun h e => h (unique_fst nd hw ha e)) id,
        h2.imp (fun h e => h (unique_fst nd hw hb e)) id⟩
    · rintro ⟨⟨w, hw, rfl⟩, h1, h2⟩
      exact ⟨w, ⟨⟨hw, h1.imp (fun h e => h (congrArg Prod.fst e)) id⟩,
        h2.imp (fun h e => h (congrArg Prod.fst e)) id⟩, rfl⟩
  have av := List.mem_map_of_mem (f := Prod.fst) ha
  have bv := List.mem_map_of_mem (f := Prod.fst) hb
  have hkeep (c : Bool) (x : Nat) (l : List Nat) (v : Nat) : v ∈ kept c x l ↔ (v = x ∧ c = true) ∨ v ∈ l := by
    cases c <;> simp [kept]
  ext v
  simp only [childTwo, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, km, hkeep,
    (nd.erase _).mem_erase_iff, nd.mem_erase_iff, dbin]
  by_cases va : v = a.1 <;> by_cases vb : v = b.1 <;> cases ka <;> cases kb <;> simp_all
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma childTwo_swap (v : List Nat) (nd : v.Nodup) (a b : Nat) (d : Nat) (hd : d < 4) (ka kb : Bool) :
    (childTwo v a b d ka kb).toFinset = (childTwo v b a (flipOp d) kb ka).toFinset := by
  have hkeep (c : Bool) (x : Nat) (l : List Nat) (y : Nat) : y ∈ kept c x l ↔ (y = x ∧ c = true) ∨ y ∈ l := by
    cases c <;> simp [kept]
  ext x
  simp only [childTwo, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, hkeep,
    (nd.erase _).mem_erase_iff, nd.mem_erase_iff, bin_comm_flip d hd a b]
  tauto
def varsOf (m : Nat) : List Nat :=
  (List.range 8).filterMap fun i => if m.testBit i then some (VAR i) else none
def subcube (z o : Nat) : Nat :=
  (List.range 256).foldr (fun r acc =>
    if (r &&& z == 0) && (r &&& o == o) then acc ||| (1 <<< r) else acc) 0
def fixWord (z o w : Nat) : Nat :=
  (List.range 256).foldr (fun r acc =>
    let fr := ((r &&& (255 ^^^ z)) ||| o) % 256
    if w.testBit fr then acc ||| (1 <<< r) else acc) 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testBit_foldr_bits (p : Nat → Bool) (l : List Nat) (r : Nat) :
    (l.foldr (fun i acc => if p i then acc ||| (1 <<< i) else acc) 0).testBit r =
      (decide (r ∈ l) && p r) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    by_cases hpa : p a = true
    · simp only [hpa, ite_true, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
      by_cases hra : r = a
      · subst hra; simp [hpa]
      · have h1 : (decide (a ≤ r) && (1 : Nat).testBit (r - a)) = false := by
          by_cases hle : a ≤ r
          · have hpos : r - a ≠ 0 := by omega
            simp only [hle, decide_true, Bool.true_and]
            exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ r - a)))
          · simp [hle]
        simp [h1, hra]
    · have hpf : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpf, Bool.false_eq_true, ite_false, ih]
      by_cases hra : r = a
      · subst hra; simp [hpf]
      · simp [hra]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma fixWord_eq_renameW (z o w : Nat) : fixWord z o w = renameW (fixRow z o) w := by
  apply Nat.eq_of_testBit_eq; intro r
  unfold fixWord
  rw [testBit_foldr_bits]
  by_cases hr : r < 256
  · rw [testBit_renameW (fixRow z o) w ⟨r, hr⟩]
    simp [hr, fixRow]
  · simp only [List.mem_range, hr, decide_false, Bool.false_and]
    exact (Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ w) (Nat.pow_le_pow_right (by decide) (by omega)))).symm
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma subcube_fixRow (z o : Nat) (hz : z < 256) (ho : o < 256) (hzo : (z &&& o) = 0) (r : Row) :
    (subcube z o).testBit (fixRow z o r).val = true := by
  unfold subcube
  rw [testBit_foldr_bits]
  have hmem : (fixRow z o r).val ∈ List.range 256 := List.mem_range.mpr (fixRow z o r).isLt
  simp only [hmem, decide_true, Bool.true_and, Bool.and_eq_true, beq_iff_eq]
  have h127 : ((r.val &&& (255 ^^^ z)) ||| o) < 256 := by
    have hr := r.isLt
    have hlt1 : (r.val &&& (255 ^^^ z)) < 256 := Nat.lt_of_le_of_lt Nat.and_le_left hr
    exact Nat.or_lt_two_pow (n := 8) hlt1 ho
  have hval : (fixRow z o r).val = ((r.val &&& (255 ^^^ z)) ||| o) := Nat.mod_eq_of_lt h127
  rw [hval]
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.zero_testBit]
    have hzi : (z.testBit i && o.testBit i) = false := by
      have := congrArg (fun x => x.testBit i) hzo; simpa [Nat.testBit_and] using this
    by_cases hi : i < 8
    · have h7 : (255 : Nat).testBit i = true := by interval_cases i <;> decide
      cases hzb : z.testBit i <;> cases hob : o.testBit i <;> simp_all [h7]
    · have hzf : z.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
      simp [hzf]
  · apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases o.testBit i <;> simp
def checkEss1 (T : Nat) (roots : List Nat) (a r s : Nat) : Bool :=
  decide (r < 256) && decide (s < 256) && (T.testBit r != T.testBit s) &&
    roots.all fun v => v == a || (v.testBit r == v.testBit s)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checkEss1_sound {T roots a r s} (h : checkEss1 T roots a r s = true) : Essential T roots a := by
  simp only [checkEss1, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨⟨r, h.1.1.1⟩, ⟨s, h.1.1.2⟩, h.1.2, fun v hv hne => (h.2 v hv).resolve_left hne⟩
def freeIn (other : List Nat) (w : Nat) : Bool := w == 0 || w == ALL256 || other.contains w
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma freeIn_sound {other : List Nat} {f : Row → Row} {a : Nat} (ok : freeIn other (renameW f a) = true) :
    Avail (other.map obs) (restrictW f (obs a)) := by
  rw [← obs_renameW]
  simp only [freeIn, Bool.or_eq_true, beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq] at ok
  rcases ok with (h0 | h1) | hm
  · exact Or.inr (Or.inl ⟨false, by rw [h0]; funext r; simp [obs]⟩)
  · exact Or.inr (Or.inl ⟨true, by rw [h1]; funext r; simp only [obs, ALL256]; have := r.isLt; exact Nat.testBit_two_pow_sub_one 256 r.val |> fun e => by simpa [this] using e⟩)
  · exact Or.inl (List.mem_map_of_mem hm)
def checkProper (w : Nat) : Bool := w != 0 && decide (w < 2^256) && !w.testBit 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checkProper_sound {w : Nat} (h : checkProper w = true) : w ≠ 0 ∧ w < 2^256 ∧ w.testBit 0 = false := by
  simp only [checkProper, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
def checkRoots (rs : List Nat) : Bool := rs.all fun a => decide (a < 2^256) && !a.testBit 0
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checkRoots_sound {rs : List Nat} (h : checkRoots rs = true) :
    ∀ a ∈ rs, a < 2^256 ∧ a.testBit 0 = false := by
  simp only [checkRoots, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact h
def carryOK (swaps : List (Nat × Nat)) (roots1 : List Nat) (T1 : Nat) (roots2 : List Nat) (T2 : Nat) : Bool :=
  swapsValid swaps && checkProper T1 && checkRoots roots1 && checkProper T2 &&
    (permWord swaps T1 == T2) && roots1.all (fun a => freeIn roots2 (permWord swaps a))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma carry_of {swaps roots1 T1 roots2 T2 L} (ok : carryOK swaps roots1 T1 roots2 T2 = true)
    (hL : Lower roots2 T2 L) : Lower roots1 T1 L := by
  simp only [carryOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨hsv, hT1⟩, hR1⟩, hT2⟩, heq⟩, hcov⟩ := ok
  have ⟨p1a, p1b, p1c⟩ := checkProper_sound hT1
  have ⟨p2a, p2b, p2c⟩ := checkProper_sound hT2
  have hR1' := checkRoots_sound hR1
  have heq' : renameW (permRow swaps) T1 = T2 := (permWord_eq_renameW swaps hsv T1 p1b).symm.trans heq
  have hcov' : ∀ a ∈ roots1, Avail (roots2.map obs) (restrictW (permRow swaps) (obs a)) := fun a ha =>
    freeIn_sound (permWord_eq_renameW swaps hsv a (hR1' a ha).1 ▸ hcov a ha)
  simpa using lower_slice p1a p1b p1c hR1' p2a p2b p2c (permRow swaps) heq' hcov' ∅ (by simp) (by simp) L hL
def liftCheck (z o : Nat) (roots : List Nat) (T : Nat) (other : List Nat) (G : Nat)
    (essPairs : List (Nat × Nat × Nat)) : Bool :=
  checkProper T && checkRoots roots && checkProper G &&
    decide (essPairs.map Prod.fst).Nodup &&
    (fixWord z o T == G) &&
    roots.all (fun a => freeIn other (fixWord z o a)) &&
    essPairs.all (fun e => checkEss1 T roots e.1 e.2.1 e.2.2 &&
      (fixWord z o e.1 == 0 || fixWord z o e.1 == ALL256))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma lift_of {z o roots T other G essPairs L} (ok : liftCheck z o roots T other G essPairs = true)
    (hL : Lower other G L) : Lower roots T (L + essPairs.length) := by
  simp only [liftCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨hT, hR⟩, hG⟩, hnd⟩, heq⟩, hcov⟩, hess⟩ := ok
  have ⟨p1a, p1b, p1c⟩ := checkProper_sound hT
  have ⟨p2a, p2b, p2c⟩ := checkProper_sound hG
  have hR' := checkRoots_sound hR
  have heq' : renameW (fixRow z o) T = G := (fixWord_eq_renameW z o T).symm.trans heq
  have hcov' : ∀ a ∈ roots, Avail (other.map obs) (restrictW (fixRow z o) (obs a)) := fun a ha =>
    freeIn_sound ((fixWord_eq_renameW z o a).symm ▸ hcov a ha)
  have hcard : (essPairs.map Prod.fst).toFinset.card = essPairs.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [← hcard]
  apply lower_slice p1a p1b p1c hR' p2a p2b p2c (fixRow z o) heq' hcov' (essPairs.map Prod.fst).toFinset _ _ L hL
  · intro a ha
    obtain ⟨⟨v, r, s⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact checkEss1_sound (hess (v, r, s) hm).1
  · intro a ha
    obtain ⟨⟨v, r, s⟩, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    have hc := (hess (v, r, s) hm).2
    simp only [Bool.or_eq_true, beq_iff_eq, fixWord_eq_renameW] at hc
    rw [← obs_renameW]
    rcases hc with h0 | h1
    · exact ⟨false, by rw [h0]; funext r'; simp [obs]⟩
    · exact ⟨true, by rw [h1]; funext r'; simp only [obs, ALL256]; have := r'.isLt; exact Nat.testBit_two_pow_sub_one 256 r'.val |> fun e => by simpa [this] using e⟩
def goodPairsCheck (T : Nat) (pos neg : List Nat) : Bool :=
  (pos.length == neg.length) &&
    (List.range pos.length).all fun i => T.testBit (pos.getD i 0) && !(T.testBit (neg.getD i 0))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma goodPairs_of {T pos neg} (ok : goodPairsCheck T pos neg = true) : goodPairs T pos neg := by
  simp only [goodPairsCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at ok
  exact ok
def autosCheck (T : Nat) (autos : List (List (Nat × Nat))) : Bool :=
  autos.all fun sw => swapsValid sw && (permWord sw T == T)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma autos_of {T autos} (ok : autosCheck T autos = true) :
    ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T := by
  simp only [autosCheck, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  exact ok
def baseCheck (pos neg : List Nat) (base : List Decor) : Bool :=
  base.all fun x => (x.2.1 == projBits pos x.1) && (x.2.2 == projBits neg x.1) && decide (x.1 < 2^256)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma base_of {pos neg base} (ok : baseCheck pos neg base = true) :
    ∀ x ∈ base, faithful pos neg x ∧ x.1 < 2^256 := by
  simp only [baseCheck, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  intro x hx
  have h := ok x hx
  exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩
def forestRootCheck (roots : List Nat) (T : Nat) (essPairs : List (Nat × Nat × Nat)) : Bool :=
  checkProper T && checkRoots roots &&
    roots.all fun a => essPairs.any fun e => (e.1 == a) && checkEss1 T roots e.1 e.2.1 e.2.2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma faithful_zero (pos neg : List Nat) : faithful pos neg (0, 0, 0) := by
  constructor
  · apply Nat.eq_of_testBit_eq; intro i; rw [testBit_projBits]; cases pos[i]? <;> simp
  · apply Nat.eq_of_testBit_eq; intro i; rw [testBit_projBits]; cases neg[i]? <;> simp
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma forall_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact ha; exact hl x hx
abbrev PoolSpec := Nat × List (Nat × Nat × Nat)
abbrev NodeSpec := List Nat × List Nat × List Nat
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma var_testBit (i : Fin 8) (r : Row) : (VAR i.val).testBit r.val = r.val.testBit i.val := by
  revert i r; decide +kernel
def sliceDirectCheck (z o zDead : Nat) (raw : List Nat) (T : Nat) (qRoots : List Nat) (qGoal : Nat) : Bool :=
  decide (z < 256) && decide (o < 256) && ((z &&& o) == 0) &&
    decide (zDead < 256) && (((z ||| zDead) &&& o) == 0) &&
    checkProper qGoal && checkRoots qRoots &&
    (fixWord (z ||| zDead) o T == qGoal) &&
    raw.all (fun a => freeIn qRoots (fixWord (z ||| zDead) o a))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma subcube_fixRow_sup (z o zDead : Nat) (hz : z < 256) (hd : zDead < 256) (ho : o < 256)
    (hzo : ((z ||| zDead) &&& o) = 0) (r : Row) :
    (subcube z o).testBit (fixRow (z ||| zDead) o r).val = true := by
  have hsub := subcube_fixRow (z ||| zDead) o (Nat.or_lt_two_pow (n := 8) hz hd) ho hzo r
  unfold subcube at hsub ⊢
  rw [testBit_foldr_bits] at hsub ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsub ⊢
  refine ⟨hsub.1, ?_, hsub.2.2⟩
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun x => x.testBit i) hsub.2.1
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at h1 ⊢
  cases hfa : (fixRow (z ||| zDead) o r).val.testBit i <;> cases hzb : z.testBit i <;> simp_all
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma slice_direct {z o zDead raw T qRoots qGoal qL}
    (ok : sliceDirectCheck z o zDead raw T qRoots qGoal = true)
    (hPrior : Lower qRoots qGoal qL) :
    Slice raw T (subcube z o) qL := by
  simp only [sliceDirectCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz, ho⟩, _hzo0⟩, hd⟩, hzo⟩, hGp⟩, hQR⟩, heq⟩, hcov⟩ := ok
  have ⟨g0, glt, gb0⟩ := checkProper_sound hGp
  refine ⟨fixRow (z ||| zDead) o, qRoots, subcube_fixRow_sup z o zDead hz hd ho hzo,
    fun a ha => freeIn_sound ((fixWord_eq_renameW (z ||| zDead) o a).symm ▸ hcov a ha),
    by rw [← obs_renameW, ← fixWord_eq_renameW, heq]; exact obs_not_const g0 glt gb0, ?_⟩
  rw [← obs_renameW, ← fixWord_eq_renameW, heq]
  exact hPrior
inductive BT (α : Type) where
  | empty : BT α
  | leaf : α → BT α
  | node : BT α → BT α → BT α
def btGet {α : Type} (d : α) : BT α → Nat → α
  | .empty, _ => d
  | .leaf x, _ => x
  | .node l r, i => if i &&& 1 == 0 then btGet d l (i >>> 1) else btGet d r (i >>> 1)
def btSet {α : Type} : Nat → BT α → Nat → α → BT α
  | 0, _, _, v => .leaf v
  | d + 1, .empty, i, v =>
    if i &&& 1 == 0 then .node (btSet d .empty (i >>> 1) v) .empty
    else .node .empty (btSet d .empty (i >>> 1) v)
  | d + 1, .leaf x, i, v =>
    if i &&& 1 == 0 then .node (btSet d (.leaf x) (i >>> 1) v) .empty
    else .node .empty (btSet d (.leaf x) (i >>> 1) v)
  | d + 1, .node l r, i, v =>
    if i &&& 1 == 0 then .node (btSet d l (i >>> 1) v) r
    else .node l (btSet d r (i >>> 1) v)
def btUpdate {α : Type} (d0 : α) : Nat → BT α → Nat → (α → α) → BT α
  | 0, .leaf x, _, f => .leaf (f x)
  | 0, _, _, f => .leaf (f d0)
  | d + 1, .empty, i, f =>
    if i &&& 1 == 0 then .node (btUpdate d0 d .empty (i >>> 1) f) .empty
    else .node .empty (btUpdate d0 d .empty (i >>> 1) f)
  | d + 1, .leaf x, i, f =>
    if i &&& 1 == 0 then .node (btUpdate d0 d (.leaf x) (i >>> 1) f) .empty
    else .node .empty (btUpdate d0 d (.leaf x) (i >>> 1) f)
  | d + 1, .node l r, i, f =>
    if i &&& 1 == 0 then .node (btUpdate d0 d l (i >>> 1) f) r
    else .node l (btUpdate d0 d r (i >>> 1) f)
def btAll {α : Type} (P : α → Prop) : BT α → Prop
  | .empty => True
  | .leaf x => P x
  | .node l r => btAll P l ∧ btAll P r
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma btAll_get {α : Type} {P : α → Prop} {d : α} {t : BT α} (ht : btAll P t) (hd : P d) (i : Nat) :
    P (btGet d t i) := by
  induction t generalizing i with
  | empty => exact hd
  | leaf x => exact ht
  | node l r ihl ihr =>
    unfold btGet
    split
    · exact ihl ht.1 _
    · exact ihr ht.2 _
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma btAll_set {α : Type} {P : α → Prop} {depth : Nat} {t : BT α} {i : Nat} {v : α}
    (ht : btAll P t) (hv : P v) : btAll P (btSet depth t i v) := by
  induction depth generalizing t i with
  | zero => exact hv
  | succ d ih =>
    cases t with
    | empty =>
      unfold btSet; split
      · exact ⟨ih trivial, trivial⟩
      · exact ⟨trivial, ih trivial⟩
    | leaf x =>
      unfold btSet; split
      · exact ⟨ih ht, trivial⟩
      · exact ⟨trivial, ih ht⟩
    | node l r =>
      unfold btSet; split
      · exact ⟨ih ht.1, ht.2⟩
      · exact ⟨ht.1, ih ht.2⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma btAll_update {α : Type} {P : α → Prop} {d0 : α} {depth : Nat} {t : BT α} {i : Nat} {f : α → α}
    (ht : btAll P t) (hd0 : P d0) (hf : ∀ x, P x → P (f x)) : btAll P (btUpdate d0 depth t i f) := by
  induction depth generalizing t i with
  | zero =>
    cases t with
    | leaf x => exact hf x ht
    | empty => exact hf d0 hd0
    | node _ _ => exact hf d0 hd0
  | succ d ih =>
    cases t with
    | empty =>
      unfold btUpdate; split
      · exact ⟨ih trivial, trivial⟩
      · exact ⟨trivial, ih trivial⟩
    | leaf x =>
      unfold btUpdate; split
      · exact ⟨ih ht, trivial⟩
      · exact ⟨trivial, ih ht⟩
    | node l r =>
      unfold btUpdate; split
      · exact ⟨ih ht.1, ht.2⟩
      · exact ⟨ht.1, ih ht.2⟩
def btOfList {α : Type} (depth : Nat) (l : List α) : BT α :=
  (l.foldl (fun p x => (p.1 + 1, btSet depth p.2 p.1 x)) (0, BT.empty)).2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma btAll_ofList {α : Type} {P : α → Prop} {depth : Nat} {l : List α}
    (h : ∀ x ∈ l, P x) : btAll P (btOfList depth l) := by
  unfold btOfList
  have hgo : ∀ (xs : List α) (acc : Nat × BT α),
      (∀ x ∈ xs, P x) → btAll P acc.2 →
      btAll P (xs.foldl (fun p x => (p.1 + 1, btSet depth p.2 p.1 x)) acc).2 := by
    intro xs
    induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons x xs ih =>
      intro acc hx hacc
      exact ih (acc.1 + 1, btSet depth acc.2 acc.1 x)
        (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        (btAll_set hacc (hx x (List.mem_cons_self ..)))
  exact hgo l (0, BT.empty) h trivial
def fastBitMask (z o i : Nat) : Nat :=
  if z.testBit i then ALL256 ^^^ VAR i else if o.testBit i then VAR i else ALL256
def subcubeFast (z o : Nat) : Nat :=
  fastBitMask z o 0 &&& fastBitMask z o 1 &&& fastBitMask z o 2 &&&
  fastBitMask z o 3 &&& fastBitMask z o 4 &&& fastBitMask z o 5 &&& fastBitMask z o 6 &&& fastBitMask z o 7
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma fastBitMask_testBit (z o i : Nat) (hi : i < 8) (r : Row) :
    (fastBitMask z o i).testBit r.val =
      (if z.testBit i then !(r.val.testBit i) else if o.testBit i then r.val.testBit i else true) := by
  have hall : ALL256.testBit r.val = true := by
    simp only [ALL256]; have hr := r.isLt; simpa [hr] using Nat.testBit_two_pow_sub_one 256 r.val
  have hvar : (VAR i).testBit r.val = r.val.testBit i := var_testBit ⟨i, hi⟩ r
  unfold fastBitMask
  split
  · simp [Nat.testBit_xor, hall, hvar]
  · split
    · exact hvar
    · exact hall
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma subcubeFast_eq_subcube (z o : Nat) (hz : z < 256) (ho : o < 256) (hzo : (z &&& o) = 0) :
    subcubeFast z o = subcube z o := by
  apply Nat.eq_of_testBit_eq; intro r
  by_cases hr : r < 256
  · have hsub : (subcube z o).testBit r = ((r &&& z == 0) && (r &&& o == o)) := by
      unfold subcube; rw [testBit_foldr_bits]; simp [hr]
    rw [hsub]
    unfold subcubeFast
    simp only [Nat.testBit_and,
      fastBitMask_testBit z o 0 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 1 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 2 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 3 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 4 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 5 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 6 (by decide) ⟨r, hr⟩,
      fastBitMask_testBit z o 7 (by decide) ⟨r, hr⟩]
    have hbit (i : Nat) (hi : i < 8) :
        ((r &&& z).testBit i = false ∧ (r &&& o).testBit i = o.testBit i) ↔
          (if z.testBit i then !r.testBit i else if o.testBit i then r.testBit i else true) = true := by
      have hzi : (z.testBit i && o.testBit i) = false := by
        have := congrArg (fun x => x.testBit i) hzo; simpa [Nat.testBit_and] using this
      simp only [Nat.testBit_and]
      cases hz' : z.testBit i <;> cases ho' : o.testBit i <;> cases hr' : r.testBit i <;> simp_all
    have heq_iff : (((r &&& z == 0) && (r &&& o == o)) = true) ↔
        ∀ i < 8, (r &&& z).testBit i = false ∧ (r &&& o).testBit i = o.testBit i := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨h1, h2⟩ i _; rw [h1, h2, Nat.zero_testBit]; exact ⟨rfl, rfl⟩
      · intro h
        constructor
        · apply Nat.eq_of_testBit_eq; intro i
          rw [Nat.zero_testBit]
          by_cases hi : i < 8
          · exact (h i hi).1
          · have hzf : z.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
            simp [Nat.testBit_and, hzf]
        · apply Nat.eq_of_testBit_eq; intro i
          by_cases hi : i < 8
          · exact (h i hi).2
          · have hof : o.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ho (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
            simp [Nat.testBit_and, hof]
    apply Bool.eq_iff_iff.mpr
    rw [heq_iff]
    simp only [Bool.and_eq_true]
    constructor
    · intro h i hi
      have := hbit i hi
      interval_cases i <;> tauto
    · intro h
      refine ⟨⟨⟨⟨⟨⟨⟨(hbit 0 (by decide)).mp (h 0 (by decide)), (hbit 1 (by decide)).mp (h 1 (by decide))⟩,
        (hbit 2 (by decide)).mp (h 2 (by decide))⟩, (hbit 3 (by decide)).mp (h 3 (by decide))⟩,
        (hbit 4 (by decide)).mp (h 4 (by decide))⟩, (hbit 5 (by decide)).mp (h 5 (by decide))⟩,
        (hbit 6 (by decide)).mp (h 6 (by decide))⟩,
        (hbit 7 (by decide)).mp (h 7 (by decide))⟩
  · have hlt_f (i : Nat) : (fastBitMask z o i).testBit r = false := by
      have hle : 256 ≤ r := by omega
      have ha : ALL256 < 2^256 := by decide
      have hv : VAR i < 2^256 := by
        unfold VAR; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · decide
        · change (0 : Nat) < 2^256; decide
      have hlt_m : fastBitMask z o i < 2^256 := by
        unfold fastBitMask; split
        · exact Nat.xor_lt_two_pow ha hv
        · split; exact hv; exact ha
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
    have hsub : (subcube z o).testBit r = false := by
      unfold subcube; rw [testBit_foldr_bits]; simp [hr]
    rw [hsub]
    unfold subcubeFast
    simp only [Nat.testBit_and, hlt_f]
    rfl
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma slice_fast_direct {z o zDead raw T qRoots qGoal qL}
    (ok : sliceDirectCheck z o zDead raw T qRoots qGoal = true)
    (hPrior : Lower qRoots qGoal qL) :
    Slice raw T (subcubeFast z o) qL := by
  have ok2 := ok
  simp only [sliceDirectCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok2
  rw [subcubeFast_eq_subcube z o ok2.1.1.1.1.1.1.1.1 ok2.1.1.1.1.1.1.1.2 ok2.1.1.1.1.1.1.2]
  exact slice_direct ok hPrior
def hashWs64 (ws : List Nat) : Nat :=
  (ws.foldl (fun h w => h + (w % 1000003) * 31) 0) &&& 63
def bucketContainsBT (bks : BT (List (List Nat))) (ws : List Nat) : Bool :=
  let s := sortNats ws
  (btGet [] bks (hashWs64 s)).contains s
def closeChildBT (pools : List BoundPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (k : Nat) (rest : List Nat) (op : Choice) : Bool :=
  let ws := choiceVal op :: rest
  pools.any (fun c => scalarPoolCut c k rest op) ||
    autos.any (fun sw => bucketContainsBT prevBks (ws.map (permWord sw)))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma closeChildBT_sound {raw T pools autos prevBks k rest op}
    (hT : T < 2^256)
    (hPools : ∀ c ∈ pools, ValidPool raw T c)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun b => ∀ xs ∈ b, Impossible T k xs.toFinset) prevBks)
    (nd : (choiceVal op :: rest).Nodup)
    (hlt : ∀ x ∈ choiceVal op :: rest, x < 2^256)
    (h : closeChildBT pools autos prevBks k rest op = true) :
    Impossible T k (choiceVal op :: rest).toFinset := by
  simp only [closeChildBT, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨c, hc, hcut⟩ | ⟨sw, hsw, hhit⟩
  · exact scalarPoolCut_sound (hPools c hc) nd hcut
  · unfold bucketContainsBT at hhit
    have hmem := List.contains_iff_mem.mp hhit
    have hb : ∀ xs ∈ btGet [] prevBks (hashWs64 (sortNats ((choiceVal op :: rest).map (permWord sw)))),
        Impossible T k xs.toFinset :=
      btAll_get hPrev (fun _ hx => (List.not_mem_nil hx).elim) _
    have himp := hb _ hmem
    rw [sortNats_toFinset] at himp
    have ⟨hsv, hfix⟩ := hAutos sw hsw
    have hvr : swapsValid sw.reverse = true := by simp only [swapsValid, List.all_reverse]; exact hsv
    have hinv_row_gen : ∀ (l : List (Nat × Nat)), swapsValid l = true →
        ∀ r : Row, permRow l.reverse (permRow l r) = r := by
      intro l hl
      induction l with
      | nil => intro r; rfl
      | cons p ps ih =>
        simp only [swapsValid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hl
        intro r
        have h1 : permRow (p :: ps).reverse (permRow (p :: ps) r) =
            swapRow p.1 p.2 (permRow ps.reverse (permRow ps (swapRow p.1 p.2 r))) := by
          simp [permRow, List.reverse_cons, List.foldl_append]
        rw [h1, ih hl.2, swapRow_invol p.1 p.2 (by omega) hl.1.2]
    have hinv_row2 : ∀ r : Row, permRow sw (permRow sw.reverse r) = r := by
      simpa using hinv_row_gen sw.reverse hvr
    have hinv_w : ∀ x : Nat, x < 2^256 → permWord sw.reverse (permWord sw x) = x := by
      intro x hx
      have h1 := permWord_eq_renameW sw hsv x hx
      have h2 := permWord_eq_renameW sw.reverse hvr (permWord sw x) (h1 ▸ renameW_lt _ x)
      rw [h2, h1]
      apply Nat.eq_of_testBit_eq; intro r
      by_cases hrr : r < 256
      · rw [testBit_renameW _ _ ⟨r, hrr⟩, testBit_renameW, hinv_row2]
      · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (renameW_lt _ _) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))),
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))]
    have hfixr : permWord sw.reverse T = T := by
      have := hinv_w T hT; rwa [hfix] at this
    have hmap_lt : ∀ a ∈ (choiceVal op :: rest).map (permWord sw), a < 2^256 := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      rw [permWord_eq_renameW sw hsv x (hlt x hx)]
      exact renameW_lt _ x
    have hrot := rotate_impossible himp sw.reverse hvr hT hfixr hmap_lt
    have hback : (((choiceVal op :: rest).map (permWord sw)).map (permWord sw.reverse)) = (choiceVal op :: rest) := by
      rw [List.map_map]
      conv_rhs => rw [← List.map_id (choiceVal op :: rest)]
      exact List.map_congr_left fun x hx => hinv_w x (hlt x hx)
    rwa [hback] at hrot
abbrev FastPool := BoundPool × List Nat × Nat
def prepPool (vals : List Nat) (c : BoundPool) : Option FastPool :=
  let miss := vals.filter (fun w => !availM c.dom c.pm w)
  if miss.length > 2 then none
  else some (c, miss, vals.countP (isConstM c.dom))
def fastPoolCut (fp : FastPool) (k : Nat) (a b d : Nat) (ka kb : Bool) : Bool :=
  let c := fp.1
  let miss := fp.2.1
  let totC := fp.2.2
  if !miss.all (fun m => (!ka && m == a) || (!kb && m == b)) then false
  else
    let dropA := if !ka && isConstM c.dom a then 1 else 0
    let dropB := if !kb && isConstM c.dom b then 1 else 0
    let z := bin d a b
    let cRest := totC - dropA - dropB + (if isConstM c.dom z then 1 else 0)
    let zIn := availM c.dom c.pm z
    let extra := if zIn then 0 else 1
    decide (k + c.paid + extra < c.lb + cRest) && (zIn || choiceOK c.dom c.pm (d, a, b))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma countP_erase {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) {l : List α} {x : α} (hx : x ∈ l) :
    (l.erase x).countP p + (if p x then 1 else 0) = l.countP p := by
  have hp := List.perm_cons_erase hx
  have h1 := List.Perm.countP_eq p hp
  simp only [List.countP_cons] at h1
  omega
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma countP_delTwo_fst (p : Nat → Bool) {ws : List Decor} {a b : Decor}
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws) (hab : a.1 ≠ b.1) (ka kb : Bool) :
    ((delTwo ws a b ka kb).map Prod.fst).countP p =
      (ws.map Prod.fst).countP p - (if !ka && p a.1 then 1 else 0) - (if !kb && p b.1 then 1 else 0) := by
  have hne : a ≠ b := fun e => hab (congrArg Prod.fst e)
  have hmap_erase : ∀ (l : List Decor) (x : Decor), (l.map Prod.fst).Nodup → x ∈ l →
      (l.erase x).map Prod.fst = (l.map Prod.fst).erase x.1 := by
    intro l x hnd hx
    induction l with
    | nil => simp at hx
    | cons y ys ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      by_cases hyx : y = x
      · subst hyx; simp
      · have hne1 : y.1 ≠ x.1 := by
          intro eq; apply hnd.1; rw [eq]
          exact List.mem_map_of_mem ((List.mem_cons.mp hx).resolve_left (Ne.symm hyx))
        have h1 : (y == x) = false := beq_false_of_ne hyx
        have h2 : (y.1 == x.1) = false := beq_false_of_ne hne1
        simp only [List.erase_cons, h1, h2, List.map_cons]
        exact congrArg (y.1 :: ·) (ih hnd.2 ((List.mem_cons.mp hx).resolve_left (Ne.symm hyx)))
  cases ka <;> cases kb
  · have hbm : b ∈ ws.erase a := (List.mem_erase_of_ne hne.symm).mpr hb
    have hnd1 : ((ws.erase a).map Prod.fst).Nodup := ((List.erase_sublist).map Prod.fst).nodup nd
    change (((ws.erase a).erase b).map Prod.fst).countP p = _
    rw [hmap_erase _ b hnd1 hbm, hmap_erase ws a nd ha]
    have ha1 : a.1 ∈ ws.map Prod.fst := List.mem_map_of_mem ha
    have hb1 : b.1 ∈ (ws.map Prod.fst).erase a.1 := (List.mem_erase_of_ne hab.symm).mpr (List.mem_map_of_mem hb)
    have c1 := countP_erase p ha1
    have c2 := countP_erase p hb1
    cases hpa : p a.1 <;> cases hpb : p b.1 <;> simp [hpa, hpb] at c1 c2 ⊢ <;> omega
  · change ((ws.erase a).map Prod.fst).countP p = _
    rw [hmap_erase ws a nd ha]
    have c1 := countP_erase p (List.mem_map_of_mem (f := Prod.fst) ha)
    cases hpa : p a.1 <;> simp [hpa] at c1 ⊢ <;> omega
  · change ((ws.erase b).map Prod.fst).countP p = _
    rw [hmap_erase ws b nd hb]
    have c1 := countP_erase p (List.mem_map_of_mem (f := Prod.fst) hb)
    cases hpb : p b.1 <;> simp [hpb] at c1 ⊢ <;> omega
  · simp [delTwo, delOne]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma fastPoolCut_sound {raw T ws a b d ka kb k c fp}
    (hP : ValidPool raw T c) (hprep : prepPool (ws.map Prod.fst) c = some fp)
    (nd : (ws.map Prod.fst).Nodup) (ha : a ∈ ws) (hb : b ∈ ws) (hab : a.1 ≠ b.1)
    (ndc : (bin d a.1 b.1 :: (delTwo ws a b ka kb).map Prod.fst).Nodup)
    (hcut : fastPoolCut fp k a.1 b.1 d ka kb = true) :
    Impossible T k (bin d a.1 b.1 :: (delTwo ws a b ka kb).map Prod.fst).toFinset := by
  unfold prepPool at hprep
  dsimp only at hprep
  split at hprep
  · simp at hprep
  · simp only [Option.some.injEq] at hprep
    subst hprep
    unfold fastPoolCut at hcut
    dsimp only at hcut
    split at hcut
    · simp at hcut
    · next hmiss =>
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, List.mem_filter, Bool.not_eq_true'] at hmiss
      have hsub := (delTwo_sub ws a b ka kb).map Prod.fst
      have h_all_avail : ((delTwo ws a b ka kb).map Prod.fst).all (availM c.dom c.pm) = true := by
        rw [List.all_eq_true]; intro w hw
        by_contra hna
        have hnf : availM c.dom c.pm w = false := Bool.eq_false_iff.mpr hna
        have hmem_ws : w ∈ ws.map Prod.fst := hsub.subset hw
        have hm := hmiss w ⟨hmem_ws, hnf⟩
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hm
        have hne_ab : a ≠ b := fun e => hab (congrArg Prod.fst e)
        have hnot_in : ∀ (x : Decor) (kx : Bool), kx = false → x ∈ ws → x.1 ∉ (delTwo ws a b ka kb).map Prod.fst → True := fun _ _ _ _ _ => trivial
        have hmem_del : ∀ u ∈ delTwo ws a b ka kb, u.1 = w → (ka = false → u ≠ a) ∧ (kb = false → u ≠ b) := by
          intro u hu _
          constructor
          · intro hka; subst hka
            have hsub1 : (delTwo ws a b false kb).Sublist (ws.erase a) := by
              cases kb <;> simp [delTwo, delOne, List.erase_sublist]
            have hu1 := hsub1.subset hu
            intro heq; subst heq
            have hnd_ws : ws.Nodup := List.Nodup.of_map Prod.fst nd
            exact List.Nodup.not_mem_erase hnd_ws hu1
          · intro hkb; subst hkb
            have hnd_ws : ws.Nodup := List.Nodup.of_map Prod.fst nd
            have hnd2 : (delOne ws a ka).Nodup := by cases ka; exact hnd_ws.erase a; exact hnd_ws
            have h2 := List.Nodup.not_mem_erase hnd2 (a := b)
            exact fun heq => h2 (heq ▸ hu)
        obtain ⟨u, hu, huw⟩ := List.mem_map.mp hw
        have ⟨hna', hnb'⟩ := hmem_del u hu huw
        rcases hm with ⟨hka, hwa⟩ | ⟨hkb, hwb⟩
        · have hu_eq : u = a := unique_fst nd ((delTwo_sub ws a b ka kb).subset hu) ha (huw.trans hwa)
          exact hna' hka hu_eq
        · have hu_eq : u = b := unique_fst nd ((delTwo_sub ws a b ka kb).subset hu) hb (huw.trans hwb)
          exact hnb' hkb hu_eq
      have hcnt := countP_delTwo_fst (isConstM c.dom) nd ha hb hab ka kb
      apply scalarPoolCut_sound (op := (d, a.1, b.1)) (rest := (delTwo ws a b ka kb).map Prod.fst) hP ndc
      unfold scalarPoolCut
      simp only [choiceVal, h_all_avail, Bool.true_and, Bool.and_true, List.countP_cons,
        Bool.and_eq_true, decide_eq_true_eq] at hcut ⊢
      rw [hcnt]
      rcases hcut with ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · cases hz : availM c.dom c.pm (bin d a.1 b.1) <;>
          cases hcz : isConstM c.dom (bin d a.1 b.1) <;>
          simp only [hz, hcz, Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false,
            Bool.and_eq_true, Bool.false_eq_true, ite_true, ite_false] at h1 ⊢ <;> omega
      · cases hz : availM c.dom c.pm (bin d a.1 b.1) <;>
          simp only [hz, Bool.not_true, Bool.not_false, Bool.true_or, Bool.false_or] at h2 ⊢ <;>
          exact h2
def evalMoveBT (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat)))
    (d : Nat) (a b z : Decor) (ka kb : Bool) : Bool :=
  let len := 1 + (n - (if ka then 0 else 1) - (if kb then 0 else 1))
  if len > cap then true else
    let rs := restCov cov (dsep a) (dsep b) ka kb
    if ((rs ||| dsep z) &&& fmask) != fmask then true else
    if z.1 == 0 || ws.any (fun v => v.1 == z.1) then true else
    if fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) then true else
      let rest := (delTwo ws a b ka kb).map Prod.fst
      closeChildBT [] autos prevBks (cap - 1) rest (d, a.1, b.1)
def testPairBT (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (a b : Decor) (d : Nat) : Bool :=
  let z := dbin d a b
  let go := evalMoveBT cap n fmask ws cov fpools autos prevBks d a b z
  go false false && go true false && go false true && go true true
def testAllBT (cap n fmask : Nat) (ws : List Decor) (cov : Cov)
    (fpools : List FastPool) (autos : List (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) : List Decor → Bool
  | [] => true
  | a :: bs =>
    bs.all (fun b => [0, 1, 2, 3].all (testPairBT cap n fmask ws cov fpools autos prevBks a b)) &&
      testAllBT cap n fmask ws cov fpools autos prevBks bs
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma evalMoveBT_sound {raw T pos neg ws fpools autos prevBks cap a b d ka kb}
    (hT : T < 2^256) (gp : goodPairs T pos neg) (hf : ∀ w ∈ ws, faithful pos neg w)
    (nd : (ws.map Prod.fst).Nodup) (hlt : ∀ w ∈ ws, w.1 < 2^256)
    (ha : a ∈ ws) (hb : b ∈ ws) (ne : a ≠ b) (hcap : 0 < cap) (_hd : d < 4)
    (hPools : ∀ fp ∈ fpools, ValidPool raw T fp.1 ∧ prepPool (ws.map Prod.fst) fp.1 = some fp)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (cap - 1) xs.toFinset) prevBks)
    (hnz : bin d a.1 b.1 ≠ 0) (hfr : bin d a.1 b.1 ∉ ws.map Prod.fst)
    (test : evalMoveBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks d a b (dbin d a b) ka kb = true) :
    Impossible T (cap - 1) ((dbin d a b :: delTwo ws a b ka kb).map Prod.fst).toFinset := by
  let z := dbin d a b
  let rest := delTwo ws a b ka kb
  let child := (z :: rest).map Prod.fst
  have sub : rest.Sublist ws := delTwo_sub ws a b ka kb
  have ndc : child.Nodup := by
    simp only [child, List.map_cons, List.nodup_cons]
    exact ⟨fun hm => hfr ((sub.map Prod.fst).subset hm), (sub.map Prod.fst).nodup nd⟩
  have hltc : ∀ x ∈ child, x < 2^256 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact bin_lt d a.1 b.1 (hlt a ha) (hlt b hb)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact hlt w (sub.subset hw)
  have hnz_b : (z.1 == 0) = false := beq_false_of_ne hnz
  have hfr_b : (ws.any (fun v => v.1 == z.1)) = false := by
    rw [Bool.eq_false_iff]; intro h; obtain ⟨v, hv, heq⟩ := List.any_eq_true.mp h
    have hvz : v.1 = bin d a.1 b.1 := beq_iff_eq.mp heq
    exact hfr (hvz ▸ List.mem_map_of_mem hv)
  have hleq : 1 + (ws.length - (if ka then 0 else 1) - (if kb then 0 else 1)) = child.length := by
    have hdl := delTwo_len ws a b ka kb ha hb ne
    simp only [child, rest, List.length_map, List.length_cons]
    omega
  intro k hk h
  have hsz := live_size h
  change child.toFinset.card ≤ k + 1 at hsz
  rw [List.toFinset_card_of_nodup ndc] at hsz
  have hlen : child.length ≤ cap := by omega
  have hcov := cov_required gp (ws := z :: rest)
    (fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact faithful_bin d (hf a ha) (hf b hb); exact hf w (sub.subset hw)) h
  have hcov_eq : (coverage (z :: rest)).1 = restCov (coverage ws) (dsep a) (dsep b) ka kb ||| dsep z := by
    change dsep z ||| (coverage rest).1 = _
    rw [cov_delTwo a b ha hb ne ka kb, Nat.or_comm]
  rw [hcov_eq] at hcov
  have hcov_b : (((restCov (coverage ws) (dsep a) (dsep b) ka kb ||| dsep z) &&& fullMask pos.length) != fullMask pos.length) = false := by
    simp [hcov]
  unfold evalMoveBT at test
  dsimp only at test
  have hnotgt : ¬(child.length > cap) := by omega
  dsimp only [z] at hcov_b hnz_b hfr_b
  simp only [hleq, hnotgt, ↓reduceIte, hcov_b, hnz_b, hfr_b, Bool.false_or, Bool.false_eq_true] at test
  have hab1 : a.1 ≠ b.1 := fun eq => ne (unique_fst nd ha hb eq)
  by_cases hfp : fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) = true
  · obtain ⟨fp, hmem, hcut⟩ := List.any_eq_true.mp hfp
    have ⟨hv, hpr⟩ := hPools fp hmem
    exact fastPoolCut_sound hv hpr nd ha hb hab1 ndc hcut k hk h
  · have hfp_f : fpools.any (fun fp => fastPoolCut fp (cap - 1) a.1 b.1 d ka kb) = false := Bool.eq_false_iff.mpr hfp
    simp only [hfp_f, Bool.false_eq_true, ↓reduceIte] at test
    exact closeChildBT_sound (raw := raw) (op := (d, a.1, b.1)) (rest := rest.map Prod.fst) hT (fun _ hm => (List.not_mem_nil hm).elim) hAutos hPrev ndc hltc test k hk h
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma testAllBT_pair {cap n fmask ws cov fpools autos prevBks l}
    (h : testAllBT cap n fmask ws cov fpools autos prevBks l = true)
    {a b : Decor} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) :
    (∀ d < 4, testPairBT cap n fmask ws cov fpools autos prevBks a b d = true) ∨
    (∀ d < 4, testPairBT cap n fmask ws cov fpools autos prevBks b a d = true) := by
  induction l with
  | nil => simp at ha
  | cons w l ih =>
    simp only [testAllBT, Bool.and_eq_true, List.all_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · have bm := (List.mem_cons.mp hb).resolve_left ne.symm
      exact Or.inl fun d hd => h.1 b bm d (by interval_cases d <;> decide)
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inr fun d hd => h.1 a ha' d (by interval_cases d <;> decide)
      · exact ih h.2 ha' hb'
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma nodeBT_sound {raw T pos neg ws fpools autos prevBks cap}
    (hT : T < 2^256) (gp : goodPairs T pos neg)
    (hf : ∀ w ∈ ws, faithful pos neg w) (nd : (ws.map Prod.fst).Nodup)
    (hlt : ∀ w ∈ ws, w.1 < 2^256) (out : T ∉ ws.map Prod.fst)
    (hPools : ∀ fp ∈ fpools, ValidPool raw T fp.1 ∧ prepPool (ws.map Prod.fst) fp.1 = some fp)
    (hAutos : ∀ sw ∈ autos, swapsValid sw = true ∧ permWord sw T = T)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (cap - 1) xs.toFinset) prevBks)
    (checks : cap = 0 ∨ testAllBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks ws = true) :
    Impossible T cap (ws.map Prod.fst).toFinset := by
  rcases checks with rfl | hcheck
  · intro k hk h
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  by_cases h0 : cap = 0
  · subst h0
    intro k hk h
    have hk0 : k = 0 := by omega
    subst hk0
    obtain ⟨hS, _⟩ := h
    exact out (List.mem_toFinset.mp (hS ▸ Finset.mem_singleton_self T))
  have hcap : 0 < cap := by omega
  apply enum_step nd out
  intro a ha b hb d hd ka kb ne hnz hfr _
  obtain ⟨a, haW, rfl⟩ := List.mem_map.mp ha
  obtain ⟨b, hbW, rfl⟩ := List.mem_map.mp hb
  have ab : a ≠ b := fun e => ne (congrArg Prod.fst e)
  have one (x y : Decor) (d' : Nat) (hd' : d' < 4) (hx : x ∈ ws) (hy : y ∈ ws) (nxy : x.1 ≠ y.1)
      (k1 k2 : Bool) (hnz' : bin d' x.1 y.1 ≠ 0) (hfr' : bin d' x.1 y.1 ∉ ws.map Prod.fst)
      (ht : testPairBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks x y d' = true) :
      Impossible T (cap - 1) (childTwo (ws.map Prod.fst) x.1 y.1 d' k1 k2).toFinset := by
    rw [← delTwo_map_toFinset nd hx hy nxy d' k1 k2]
    have hem : evalMoveBT cap ws.length (fullMask pos.length) ws (coverage ws) fpools autos prevBks d' x y (dbin d' x y) k1 k2 = true := by
      simp only [testPairBT, Bool.and_eq_true] at ht
      cases k1 <;> cases k2 <;> first | exact ht.1.1.1 | exact ht.1.2 | exact ht.1.1.2 | exact ht.2
    exact evalMoveBT_sound hT gp hf nd hlt hx hy (fun e => nxy (congrArg Prod.fst e)) hcap hd' hPools hAutos hPrev hnz' hfr' hem
  rcases testAllBT_pair hcheck haW hbW ab with hh | hh
  · exact one a b d hd haW hbW ne ka kb hnz hfr (hh d hd)
  · rw [childTwo_swap _ nd _ _ d hd]
    have hfl := flipOp_lt hd
    exact one b a (flipOp d) hfl hbW haW ne.symm kb ka
      (bin_comm_flip d hd a.1 b.1 ▸ hnz) (bin_comm_flip d hd a.1 b.1 ▸ hfr) (hh _ hfl)
def buildWiresBT (depth : Nat) (base : List Decor) (steps : List (Nat × Nat × Nat)) : BT Decor :=
  let init := (base.length, btOfList depth base)
  (steps.foldl (fun p s =>
    let a := btGet (0, 0, 0) p.2 s.2.1
    let b := btGet (0, 0, 0) p.2 s.2.2
    (p.1 + 1, btSet depth p.2 p.1 (dbin s.1 a b))) init).2
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma buildWiresBT_faithful {depth pos neg base steps}
    (hbase : ∀ x ∈ base, faithful pos neg x ∧ x.1 < 2^256) :
    btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) (buildWiresBT depth base steps) := by
  have hdef : faithful pos neg (0, 0, 0) ∧ (0 : Nat) < 2^256 := ⟨faithful_zero pos neg, by decide⟩
  unfold buildWiresBT
  have h0 : btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) (btOfList depth base) := btAll_ofList hbase
  have hgo : ∀ (ss : List (Nat × Nat × Nat)) (acc : Nat × BT Decor),
      btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) acc.2 →
      btAll (fun x => faithful pos neg x ∧ x.1 < 2^256)
        (ss.foldl (fun p s => (p.1 + 1, btSet depth p.2 p.1 (dbin s.1 (btGet (0, 0, 0) p.2 s.2.1) (btGet (0, 0, 0) p.2 s.2.2)))) acc).2 := by
    intro ss
    induction ss with
    | nil => intro acc hacc; exact hacc
    | cons s ss ih =>
      intro acc hacc
      have ha := btAll_get hacc hdef s.2.1
      have hb := btAll_get hacc hdef s.2.2
      exact ih _ (btAll_set hacc ⟨faithful_bin s.1 ha.1 hb.1, bin_lt s.1 _ _ ha.2 hb.2⟩)
  exact hgo steps (base.length, btOfList depth base) h0
def buildPoolsBT (pdepth : Nat) (W : BT Decor) (raw : List Nat) (slices : BT (Option (Nat × Nat)))
    (pspecs : List PoolSpec) : BT (Option BoundPool) :=
  btOfList pdepth (pspecs.map fun (slIdx, chIdxs) =>
    match btGet none slices slIdx with
    | none => none
    | some (dom, lb) =>
      let cs := chIdxs.map fun (op, ia, ib) => (op, (btGet (0, 0, 0) W ia).1, (btGet (0, 0, 0) W ib).1)
      materialize raw cs dom lb)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma buildPoolsBT_sound {pdepth} {W : BT Decor} {raw T} {slices : BT (Option (Nat × Nat))} {pspecs : List PoolSpec}
    (hSlices : btAll (fun o => ∀ p, o = some p → Slice raw T p.1 p.2) slices) :
    btAll (fun o => ∀ c, o = some c → ValidPool raw T c) (buildPoolsBT pdepth W raw slices pspecs) := by
  apply btAll_ofList
  intro o ho c hc
  obtain ⟨⟨slIdx, chIdxs⟩, _, hmat⟩ := List.mem_map.mp ho
  dsimp only at hmat
  have hsl := btAll_get (d := none) hSlices (fun _ h => by simp at h) slIdx
  cases heq : btGet none slices slIdx with
  | none => rw [heq] at hmat; exact absurd (hmat.trans hc) (by simp)
  | some sl =>
    rw [heq] at hmat
    exact materialize_sound (hsl sl heq) (hmat.trans hc)
def checkNodeBT (W : BT Decor) (T fmask : Nat)
    (poolTable : BT (Option BoundPool)) (autosTable : BT (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (k : Nat) (ns : NodeSpec) : Bool :=
  let ws := ns.1.map fun idx => btGet (0, 0, 0) W idx
  let vals := ws.map Prod.fst
  let fpools := ns.2.1.filterMap fun pIdx =>
    match btGet none poolTable pIdx with
    | none => none
    | some c => prepPool vals c
  let nodeAutos := ns.2.2.map fun aIdx => btGet [] autosTable aIdx
  decide vals.Nodup && !(vals.contains T) &&
    (k == 0 || testAllBT k ws.length fmask ws (coverage ws) fpools nodeAutos prevBks ws)
def checkNodesBT (W : BT Decor) (T fmask : Nat)
    (poolTable : BT (Option BoundPool)) (autosTable : BT (List (Nat × Nat)))
    (prevBks : BT (List (List Nat))) (k : Nat) (nodes : List NodeSpec) : Bool :=
  nodes.all (checkNodeBT W T fmask poolTable autosTable prevBks k)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma checkNodeBT_sound {W : BT Decor} {raw pos neg T poolTable autosTable prevBks k ns}
    (hT : T < 2^256) (gp : goodPairs T pos neg)
    (hW : btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) W)
    (hPoolTable : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) poolTable)
    (hAutos : btAll (fun sw => swapsValid sw = true ∧ permWord sw T = T) autosTable)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (k - 1) xs.toFinset) prevBks)
    (ok : checkNodeBT W T (fullMask pos.length) poolTable autosTable prevBks k ns = true) :
    Impossible T k ((ns.1.map fun idx => (btGet (0, 0, 0) W idx).1).toFinset) := by
  have hdef : faithful pos neg (0, 0, 0) ∧ (0 : Nat) < 2^256 := ⟨faithful_zero pos neg, by decide⟩
  have hget (idx : Nat) : faithful pos neg (btGet (0, 0, 0) W idx) ∧ (btGet (0, 0, 0) W idx).1 < 2^256 :=
    btAll_get hW hdef idx
  unfold checkNodeBT at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, Bool.or_eq_true, beq_iff_eq] at ok
  let ws := ns.1.map fun idx => btGet (0, 0, 0) W idx
  have hmap : ws.map Prod.fst = ns.1.map fun idx => (btGet (0, 0, 0) W idx).1 := by simp [ws, List.map_map, Function.comp_def]
  rw [← hmap]
  apply nodeBT_sound hT gp
    (fun w hw => by obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hw; exact (hget idx).1)
    ok.1.1
    (fun w hw => by obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hw; exact (hget idx).2)
    (of_decide_eq_false ok.1.2)
    (fun fp hfp => by
      obtain ⟨pIdx, _, hmat⟩ := List.mem_filterMap.mp hfp
      cases heq : btGet none poolTable pIdx with
      | none => simp [heq] at hmat
      | some c =>
        simp only [heq] at hmat
        have hvc := btAll_get hPoolTable (fun _ h => by simp at h) pIdx c heq
        have hfp_eq : fp.1 = c := by
          unfold prepPool at hmat
          dsimp only at hmat
          split at hmat
          · simp at hmat
          · simp only [Option.some.injEq] at hmat; rw [← hmat]
        rw [hfp_eq]
        exact ⟨hvc, hmat⟩)
    (fun sw hsw => by
      obtain ⟨aIdx, _, rfl⟩ := List.mem_map.mp hsw
      exact btAll_get hAutos ⟨rfl, rfl⟩ aIdx)
    hPrev ok.2
def nodeValsBT (W : BT Decor) (ns : NodeSpec) : List Nat :=
  sortNats (ns.1.map fun idx => (btGet (0, 0, 0) W idx).1)
def buildBucketsBT (W : BT Decor) (nodes : List NodeSpec) : BT (List (List Nat)) :=
  nodes.foldl (fun acc ns =>
    let xs := nodeValsBT W ns
    btUpdate [] 6 acc (hashWs64 xs) (fun b => if b.contains xs then b else xs :: b)) BT.empty
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma buildBucketsBT_sound {W : BT Decor} {raw pos neg T poolTable autosTable prevBks k}
    {nodes : List NodeSpec}
    (hT : T < 2^256) (gp : goodPairs T pos neg)
    (hW : btAll (fun x => faithful pos neg x ∧ x.1 < 2^256) W)
    (hPoolTable : btAll (fun o => ∀ c, o = some c → ValidPool raw T c) poolTable)
    (hAutos : btAll (fun sw => swapsValid sw = true ∧ permWord sw T = T) autosTable)
    (hPrev : btAll (fun bk => ∀ xs ∈ bk, Impossible T (k - 1) xs.toFinset) prevBks)
    (hNodes : checkNodesBT W T (fullMask pos.length) poolTable autosTable prevBks k nodes = true) :
    btAll (fun bk => ∀ xs ∈ bk, Impossible T k xs.toFinset) (buildBucketsBT W nodes) := by
  have hmem : ∀ ns ∈ nodes, Impossible T k (nodeValsBT W ns).toFinset := fun ns hns => by
    unfold nodeValsBT; rw [sortNats_toFinset]
    exact checkNodeBT_sound hT gp hW hPoolTable hAutos hPrev (List.all_eq_true.mp hNodes ns hns)
  clear hNodes
  unfold buildBucketsBT
  have hinit : btAll (fun bk => ∀ xs ∈ bk, Impossible T k xs.toFinset) (BT.empty : BT (List (List Nat))) := trivial
  generalize (BT.empty : BT (List (List Nat))) = acc at hinit ⊢
  induction nodes generalizing acc with
  | nil => exact hinit
  | cons ns rest ih =>
    apply ih (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    apply btAll_update hinit (fun _ h => (List.not_mem_nil h).elim)
    intro b hb ys hys
    split at hys
    · exact hb ys hys
    · rcases List.mem_cons.mp hys with rfl | hys'
      · exact hmem ns (List.mem_cons_self ..)
      · exact hb ys hys'
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma lower_of_forestBT {roots T cap} {topBks : BT (List (List Nat))} {essPairs : List (Nat × Nat × Nat)}
    (ok : forestRootCheck roots T essPairs = true)
    (hTop : btAll (fun bk => ∀ xs ∈ bk, Impossible T cap xs.toFinset) topBks)
    (hRoot : bucketContainsBT topBks roots = true) :
    Lower roots T (cap + 1) := by
  simp only [forestRootCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨hT, hR⟩, hess⟩ := ok
  have ⟨p1, p2, p3⟩ := checkProper_sound hT
  have hR' := checkRoots_sound hR
  have hEss' : ∀ a ∈ roots, Essential T roots a := fun a ha => by
    obtain ⟨⟨v, r, s⟩, _, rfl, he⟩ := hess a ha
    exact checkEss1_sound he
  have hImp : Impossible T cap (sortNats roots).toFinset := by
    unfold bucketContainsBT at hRoot
    exact btAll_get hTop (fun _ h => (List.not_mem_nil h).elim) _ _ (List.contains_iff_mem.mp hRoot)
  rw [sortNats_toFinset] at hImp
  exact lower_of_impossible p1 p2 p3 hR' hEss' hImp

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

lemma sw_extract_samples {n : ℕ} (roots : List Nat) (T : Nat) (sign : Bool)
    (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (hr : roots.all (fun a => decide (a < 2^256) && !a.testBit 0) = true)
    (samples : Row → Fin n → Bool)
    (inputs : ∀ r : Row, roots.map (fun a => a.testBit r.val) = List.ofFn (samples r))
    (gs : List Gate) (o : Nat)
    (legal : ∀ g ∈ gs, (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2)
    (he : ∀ r : Row, Circuit.eval ⟨gs, o⟩ (List.ofFn (samples r)) = (sign != T.testBit r.val)) :
    ∃ k S, k ≤ gs.countP isBin ∧ Live T k S ∧ ∀ a ∈ S, a ∈ roots := by
  let seeds : List SWire := (roots).map (fun v => (false, v))
  have hseeds_lt : ∀ u ∈ seeds, u.2 < 2^256 ∧ u.2.testBit 0 = false := by
    intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    have h1 := List.all_eq_true.mp hr v hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact h1
  let final := swExec gs seeds
  let out := final.getD o swZero
  have hfinal_lt : out.2 < 2^256 ∧ out.2.testBit 0 = false := by
    simp only [out, List.getD_eq_getElem?_getD]
    cases eq : final[o]? with
    | none => exact ⟨by decide, by decide⟩
    | some a => exact swExec_lt gs seeds hseeds_lt a (List.mem_of_getElem? eq)
  have hread_seeds (r : Row) : seeds.map (swRead r.val) = List.ofFn (samples r) := by
    simpa [seeds, List.map_map, Function.comp_def, swRead] using inputs r
  have hev (r : Row) : swRead r.val out = (sign != T.testBit r.val) := by
    have h1 := (swRead_get r.val final o).symm
    rw [show final = swExec gs seeds from rfl, swExec_read r.val gs seeds legal, hread_seeds r] at h1
    exact h1.trans (he r)
  have hout0 : out.1 = sign := by
    have h0 := hev 0
    simp only [swRead, Fin.val_zero, hfinal_lt.2, hTb0, Bool.bne_false] at h0
    exact h0
  have hout2 : out.2 = T := by
    apply Nat.eq_of_testBit_eq; intro r
    by_cases hr : r < 256
    · have h := hev ⟨r, hr⟩
      cases hs : sign <;> simpa [swRead, hout0, hs] using h
    · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hfinal_lt.1 (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hTlt (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hfound : T ∈ reps final := by
    rw [← hout2]
    exact (get_simple final o).resolve_left (hout2.symm ▸ hT0)
  obtain ⟨k, S, hk, hlive, hsub⟩ := extract_live hT0 gs seeds hfound
  refine ⟨k, S, hk, hlive, ?_⟩
  simpa [reps, seeds, List.map_map, Function.comp_def] using hsub

theorem circuit_lower_on_samples {n : Nat} {f : (Fin n → Bool) → Bool} (roots : List Nat)
    (T : Nat) (sign : Bool) (hT0 : T ≠ 0) (hTlt : T < 2^256) (hTb0 : T.testBit 0 = false)
    (hr : roots.all (fun a => decide (a < 2^256) && !a.testBit 0) = true)
    (samples : Row → Fin n → Bool)
    (inputs : ∀ r : Row, roots.map (fun a => a.testBit r.val) = List.ofFn (samples r))
    (wanted : ∀ r : Row, f (samples r) = (sign != T.testBit r.val))
    {L : Nat} (lb : Lower roots T L)
    {C : Circuit} (fan : FanInTwo C) (ev : ∀ a, C.eval (List.ofFn a) = f a) :
    L ≤ C.gates.countP isBin := by
  obtain ⟨k, S, hk, live, sub⟩ := sw_extract_samples roots T sign hT0 hTlt hTb0 hr samples inputs
    C.gates C.output (by
      intro g hg
      obtain ⟨ops,len⟩ := fan g hg
      exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using ops,len⟩)
    (fun r => (ev (samples r)).trans (wanted r))
  have run := live_to_run live S.toList (Finset.nodup_toList _) (by simp)
  have sup : Supply (roots.map obs) (S.toList.map obs) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    exact Or.inl (List.mem_map_of_mem (sub a (Finset.mem_toList.mp ha)))
  obtain ⟨q, w, reach, av, bound⟩ :=
    contraction (obs_not_const hT0 hTlt hTb0) run (roots.map obs)
      (show Reach (roots.map obs) 0 (roots.map obs) from rfl) sup
  have lo := lb q w reach av
  omega

def fields6 (v w n : Nat) := (List.range n).map fun j => (v >>> (w*j)) % (2^w)
def unpack6node (r a b c : Nat) (v : Nat) : NodeSpec :=
  let raw := (List.range r).filter (v.testBit ·)
  let w := v >>> r
  let nw := w % 16
  let np := (w >>> 4) % 256
  let na := (w >>> 12) % 32
  let vals := w >>> 17
  (raw ++ fields6 vals a nw, fields6 (vals >>> (nw*a)) b np, 0 :: fields6 (vals >>> (nw*a+np*b)) c na)
def unpack6gate (w v : Nat) : Nat × Nat × Nat := (v%4,(v >>> 2) % (2^w),v >>> (2+w))
def unpack6pool (s w v : Nat) : PoolSpec :=
  let sel := v%(2^s)
  let rest := v >>> s
  (sel, (fields6 (rest >>> 6) (2+2*w) (rest % 64)).map (unpack6gate w))
def v3R : List Nat := varsOf 7
def v3G : Nat := 0xe8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8e8
def v3Pos : List Nat := [5,6,3,3,6,5]
def v3Neg : List Nat := [4,4,1,2,2,1]
def v3Mask : Nat := fullMask 6
def v3Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,45,36),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,30,24),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,51,3)]
def v3Steps : List (Nat × Nat × Nat) := []
def v3W : BT Decor := buildWiresBT 2 v3Base v3Steps
def v3AutoList : List (List (Nat × Nat)) := [[],[(1,2)],[(0,1)],[(0,2)],[(1,2),(0,1)],[(1,2),(0,2)]]
def v3Autos : BT (List (Nat × Nat)) := btOfList 3 v3AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Pairs : goodPairs v3G v3Pos v3Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3BaseOk : ∀ x ∈ v3Base, faithful v3Pos v3Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3WOk : btAll (fun x => faithful v3Pos v3Neg x ∧ x.1 < 2^256) v3W := buildWiresBT_faithful v3BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v3G = v3G) v3Autos := btAll_ofList (autos_of (by decide +kernel))
def v3SliceList : List (Option (Nat × Nat)) := []
def v3Slices : BT (Option (Nat × Nat)) := btOfList 1 v3SliceList
def v3Specs : List PoolSpec := []
def v3Pools : BT (Option BoundPool) := buildPoolsBT 1 v3W v3R v3Slices v3Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v3R v3G p.1 p.2) v3Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v3R v3G p.1 p.2) (fun _ h => (List.not_mem_nil h).elim)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v3R v3G c) v3Pools := buildPoolsBT_sound v3SlicesOk
def v3Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v3G (3 - 1) xs.toFinset) v3Empty := trivial
def v3Block3_0 : List NodeSpec := [([0,1,2],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Test3_0 : checkNodesBT v3W v3G v3Mask v3Pools v3Autos v3Empty 3 v3Block3_0 = true := by decide +kernel
def v3Nodes3 : List NodeSpec := v3Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Check3 : checkNodesBT v3W v3G v3Mask v3Pools v3Autos v3Empty 3 v3Nodes3 = true := v3Test3_0
def v3Bucket3 : BT (List (List Nat)) := buildBucketsBT v3W v3Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v3G 3 xs.toFinset) v3Bucket3 := buildBucketsBT_sound (by decide) v3Pairs v3WOk v3PoolsOk v3AutosOk v3EmptyOk v3Check3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v3Bound : Lower v3R v3G 4 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,1,5)]) (by decide +kernel) v3Bucket3Ok (by decide +kernel)
def v4R : List Nat := varsOf 11
def v4G : Nat := 0xee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88ee88
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v4Bound : Lower v4R v4G 4 := carry_of (swaps := [(2,3)]) (roots2 := v3R) (T2 := v3G) (by decide +kernel) v3Bound
def v5R : List Nat := varsOf 13
def v5G : Nat := 0xfaa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0faa0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v5Bound : Lower v5R v5G 4 := carry_of (swaps := [(2,3),(1,2)]) (roots2 := v3R) (T2 := v3G) (by decide +kernel) v3Bound
def v6R : List Nat := varsOf 14
def v6G : Nat := 0xfcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v6Bound : Lower v6R v6G 4 := carry_of (swaps := [(2,3),(1,2),(0,1)]) (roots2 := v3R) (T2 := v3G) (by decide +kernel) v3Bound
def v2R : List Nat := varsOf 15
def v2G : Nat := 0xe880e880e880e880e880e880e880e880e880e880e880e880e880e880e880e880
def v2Pos : List Nat := [13,14,14,13,11,14,7,7,11,7,13,11]
def v2Neg : List Nat := [12,12,10,5,3,6,6,5,10,3,9,9]
def v2Mask : Nat := fullMask 12
def v2Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,4057,3736),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,3062,884),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,1775,235),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,3391,3335)]
def v2Steps : List (Nat × Nat × Nat) := [(0,0,1),(0,0,2),(0,1,2),(0,4,5),(2,2,4),(2,3,7)]
def v2W : BT Decor := buildWiresBT 4 v2Base v2Steps
def v2AutoList : List (List (Nat × Nat)) := [[],[(2,3)],[(1,2)],[(1,3)],[(0,1)],[(0,2)],[(0,3)],[(2,3),(1,2)],[(2,3),(1,3)],[(2,3),(0,1)],[(1,2),(0,1)],[(1,3),(0,1)],[(1,2),(0,2)],[(2,3),(0,2)],[(1,3),(0,2)],[(1,3),(0,3)],[(2,3),(0,3)],[(1,2),(0,3)],[(2,3),(1,2),(0,1)],[(2,3),(1,3),(0,1)],[(2,3),(1,2),(0,2)],[(2,3),(1,3),(0,2)],[(2,3),(1,3),(0,3)],[(2,3),(1,2),(0,3)]]
def v2Autos : BT (List (Nat × Nat)) := btOfList 5 v2AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Pairs : goodPairs v2G v2Pos v2Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2BaseOk : ∀ x ∈ v2Base, faithful v2Pos v2Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2WOk : btAll (fun x => faithful v2Pos v2Neg x ∧ x.1 < 2^256) v2W := buildWiresBT_faithful v2BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v2G = v2G) v2Autos := btAll_ofList (autos_of (by decide +kernel))
def v2SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,4),some (subcubeFast 0 2,4),some (subcubeFast 0 4,4),some (subcubeFast 0 8,4)]
def v2Slices : BT (Option (Nat × Nat)) := btOfList 2 v2SliceList
def v2Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v2Pools : BT (Option BoundPool) := buildPoolsBT 2 v2W v2R v2Slices v2Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Slice3 : Slice v2R v2G (subcubeFast 0 8) 4 := slice_fast_direct (zDead := 0) (qRoots := v3R) (qGoal := v3G) (by decide +kernel) v3Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Slice2 : Slice v2R v2G (subcubeFast 0 4) 4 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Slice1 : Slice v2R v2G (subcubeFast 0 2) 4 := slice_fast_direct (zDead := 0) (qRoots := v5R) (qGoal := v5G) (by decide +kernel) v5Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Slice0 : Slice v2R v2G (subcubeFast 0 1) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v2R v2G p.1 p.2) v2Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v2R v2G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v2Slice0) (forall_cons (fun _ h => by cases h; exact v2Slice1) (forall_cons (fun _ h => by cases h; exact v2Slice2) (forall_cons (fun _ h => by cases h; exact v2Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v2R v2G c) v2Pools := buildPoolsBT_sound v2SlicesOk
def v2Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v2G (3 - 1) xs.toFinset) v2Empty := trivial
def v2Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Test3_0 : checkNodesBT v2W v2G v2Mask v2Pools v2Autos v2Empty 3 v2Block3_0 = true := by decide +kernel
def v2Nodes3 : List NodeSpec := v2Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Check3 : checkNodesBT v2W v2G v2Mask v2Pools v2Autos v2Empty 3 v2Nodes3 = true := v2Test3_0
def v2Bucket3 : BT (List (List Nat)) := buildBucketsBT v2W v2Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v2G 3 xs.toFinset) v2Bucket3 := buildBucketsBT_sound (by decide) v2Pairs v2WOk v2PoolsOk v2AutosOk v2EmptyOk v2Check3
def v2Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Test4_0 : checkNodesBT v2W v2G v2Mask v2Pools v2Autos v2Bucket3 4 v2Block4_0 = true := by decide +kernel
def v2Nodes4 : List NodeSpec := v2Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Check4 : checkNodesBT v2W v2G v2Mask v2Pools v2Autos v2Bucket3 4 v2Nodes4 = true := v2Test4_0
def v2Bucket4 : BT (List (List Nat)) := buildBucketsBT v2W v2Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v2G 4 xs.toFinset) v2Bucket4 := buildBucketsBT_sound (by decide) v2Pairs v2WOk v2PoolsOk v2AutosOk v2Bucket3Ok v2Check4
def v2Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Test5_0 : checkNodesBT v2W v2G v2Mask v2Pools v2Autos v2Bucket4 5 v2Block5_0 = true := by decide +kernel
def v2Nodes5 : List NodeSpec := v2Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Check5 : checkNodesBT v2W v2G v2Mask v2Pools v2Autos v2Bucket4 5 v2Nodes5 = true := v2Test5_0
def v2Bucket5 : BT (List (List Nat)) := buildBucketsBT v2W v2Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v2G 5 xs.toFinset) v2Bucket5 := buildBucketsBT_sound (by decide) v2Pairs v2WOk v2PoolsOk v2AutosOk v2Bucket4Ok v2Check5
def v2Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Test6_0 : checkNodesBT v2W v2G v2Mask v2Pools v2Autos v2Bucket5 6 v2Block6_0 = true := by decide +kernel
def v2Nodes6 : List NodeSpec := v2Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Check6 : checkNodesBT v2W v2G v2Mask v2Pools v2Autos v2Bucket5 6 v2Nodes6 = true := v2Test6_0
def v2Bucket6 : BT (List (List Nat)) := buildBucketsBT v2W v2Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v2G 6 xs.toFinset) v2Bucket6 := buildBucketsBT_sound (by decide) v2Pairs v2WOk v2PoolsOk v2AutosOk v2Bucket5Ok v2Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v2Bound : Lower v2R v2G 7 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 3,3,11)]) (by decide +kernel) v2Bucket6Ok (by decide +kernel)
def v1R : List Nat := varsOf 31
def v1G : Nat := 0xea88e880ea88e880ea88e880ea88e880ea88e880ea88e880ea88e880ea88e880
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v1Bound : Lower v1R v1G 8 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,3,19)]) (by decide +kernel) v2Bound
def v7R : List Nat := varsOf 47
def v7G : Nat := 0xe8c0e8c0e880e880e8c0e8c0e880e880e8c0e8c0e880e880e8c0e8c0e880e880
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v7Bound : Lower v7R v7G 8 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,6,38)]) (by decide +kernel) v2Bound
def v9R : List Nat := varsOf 35
def v9G : Nat := 0xeeeeeeee88888888eeeeeeee88888888eeeeeeee88888888eeeeeeee88888888
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v9Bound : Lower v9R v9G 4 := carry_of (swaps := [(4,5),(3,5),(2,5)]) (roots2 := v3R) (T2 := v3G) (by decide +kernel) v3Bound
def v8R : List Nat := varsOf 51
def v8G : Nat := 0xeeeecccc88888888eeeecccc88888888eeeecccc88888888eeeecccc88888888
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v8Bound : Lower v8R v8G 5 := lift_of (z := 0) (o := 16) (essPairs := [(VAR 4,33,49)]) (by decide +kernel) v9Bound
def v12R : List Nat := varsOf 22
def v12G : Nat := 0xfcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0fcfcc0c0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v12Bound : Lower v12R v12G 4 := carry_of (swaps := [(3,4),(2,4),(1,2),(0,1)]) (roots2 := v3R) (T2 := v3G) (by decide +kernel) v3Bound
def v11R : List Nat := varsOf 23
def v11G : Nat := 0xe8e8c0c0e8e8c0c0e8e8c0c0e8e8c0c0e8e8c0c0e8e8c0c0e8e8c0c0e8e8c0c0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v11Bound : Lower v11R v11G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,18,19)]) (by decide +kernel) v12Bound
def v13R : List Nat := varsOf 39
def v13G : Nat := 0xe8e8e8e888888888e8e8e8e888888888e8e8e8e888888888e8e8e8e888888888
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v13Bound : Lower v13R v13G 5 := lift_of (z := 0) (o := 4) (essPairs := [(VAR 2,33,37)]) (by decide +kernel) v9Bound
def v14R : List Nat := varsOf 54
def v14G : Nat := 0xfcfcc0c0ccccc0c0fcfcc0c0ccccc0c0fcfcc0c0ccccc0c0fcfcc0c0ccccc0c0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v14Bound : Lower v14R v14G 5 := lift_of (z := 0) (o := 32) (essPairs := [(VAR 5,20,52)]) (by decide +kernel) v12Bound
def v10R : List Nat := varsOf 55
def v10G : Nat := 0xe8e8c0c088888080e8e8c0c088888080e8e8c0c088888080e8e8c0c088888080
def v10Pos : List Nat := [38,53,7,7,19,38,7,19,38,53,19,53,53]
def v10Neg : List Nat := [36,52,5,6,18,34,3,3,6,21,17,49,37]
def v10Mask : Nat := fullMask 13
def v10Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,7902,7876),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,1533,504),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,7023,4879),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,7826,3602),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,6947,6179)]
def v10Steps : List (Nat × Nat × Nat) := []
def v10W : BT Decor := buildWiresBT 3 v10Base v10Steps
def v10AutoList : List (List (Nat × Nat)) := [[],[(4,5),(0,2)]]
def v10Autos : BT (List (Nat × Nat)) := btOfList 1 v10AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Pairs : goodPairs v10G v10Pos v10Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10BaseOk : ∀ x ∈ v10Base, faithful v10Pos v10Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10WOk : btAll (fun x => faithful v10Pos v10Neg x ∧ x.1 < 2^256) v10W := buildWiresBT_faithful v10BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v10G = v10G) v10Autos := btAll_ofList (autos_of (by decide +kernel))
def v10SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,5),some (subcubeFast 0 4,5),some (subcubeFast 0 16,5),some (subcubeFast 0 32,5)]
def v10Slices : BT (Option (Nat × Nat)) := btOfList 2 v10SliceList
def v10Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v10Pools : BT (Option BoundPool) := buildPoolsBT 2 v10W v10R v10Slices v10Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice3 : Slice v10R v10G (subcubeFast 0 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v11R) (qGoal := v11G) (by decide +kernel) v11Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice2 : Slice v10R v10G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v13R) (qGoal := v13G) (by decide +kernel) v13Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice1 : Slice v10R v10G (subcubeFast 0 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Slice0 : Slice v10R v10G (subcubeFast 0 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v14R) (qGoal := v14G) (by decide +kernel) v14Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v10R v10G p.1 p.2) v10Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v10R v10G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v10Slice0) (forall_cons (fun _ h => by cases h; exact v10Slice1) (forall_cons (fun _ h => by cases h; exact v10Slice2) (forall_cons (fun _ h => by cases h; exact v10Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v10R v10G c) v10Pools := buildPoolsBT_sound v10SlicesOk
def v10Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v10G (6 - 1) xs.toFinset) v10Empty := trivial
def v10Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Test6_0 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Empty 6 v10Block6_0 = true := by decide +kernel
def v10Nodes6 : List NodeSpec := v10Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Check6 : checkNodesBT v10W v10G v10Mask v10Pools v10Autos v10Empty 6 v10Nodes6 = true := v10Test6_0
def v10Bucket6 : BT (List (List Nat)) := buildBucketsBT v10W v10Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v10G 6 xs.toFinset) v10Bucket6 := buildBucketsBT_sound (by decide) v10Pairs v10WOk v10PoolsOk v10AutosOk v10EmptyOk v10Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v10Bound : Lower v10R v10G 7 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 4,3,19),(VAR 5,6,38)]) (by decide +kernel) v10Bucket6Ok (by decide +kernel)
def v15R : List Nat := varsOf 26
def v15G : Nat := 0xffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00ffcccc00
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v15Bound : Lower v15R v15G 4 := carry_of (swaps := [(2,4),(1,3),(0,1)]) (roots2 := v3R) (T2 := v3G) (by decide +kernel) v3Bound
def v16R : List Nat := varsOf 27
def v16G : Nat := 0xaa888800aa888800aa888800aa888800aa888800aa888800aa888800aa888800
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v16Bound : Lower v16R v16G 5 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,10,11)]) (by decide +kernel) v15Bound
def v18R : List Nat := varsOf 28
def v18G : Nat := 0xfff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000fff0f000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v18Bound : Lower v18R v18G 4 := carry_of (swaps := [(3,4),(2,4),(1,3),(0,2)]) (roots2 := v3R) (T2 := v3G) (by decide +kernel) v3Bound
def v17R : List Nat := varsOf 60
def v17G : Nat := 0xfff0f000ff00f000fff0f000ff00f000fff0f000ff00f000fff0f000ff00f000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v17Bound : Lower v17R v17G 5 := lift_of (z := 0) (o := 32) (essPairs := [(VAR 5,20,52)]) (by decide +kernel) v18Bound
def v19R : List Nat := varsOf 61
def v19G : Nat := 0xaaa0a000aa00a000aaa0a000aa00a000aaa0a000aa00a000aaa0a000aa00a000
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v19Bound : Lower v19R v19G 6 := lift_of (z := 0) (o := 33) (essPairs := [(VAR 0,12,13),(VAR 5,21,53)]) (by decide +kernel) v18Bound
def v20R : List Nat := varsOf 23
def v20G : Nat := 0xeaeae8e8eaeae8e8eaeae8e8eaeae8e8eaeae8e8eaeae8e8eaeae8e8eaeae8e8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v20Bound : Lower v20R v20G 5 := lift_of (z := 16) (o := 0) (essPairs := [(VAR 4,1,17)]) (by decide +kernel) v3Bound
def v22R : List Nat := varsOf 30
def v22G : Nat := 0xfffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0fffcfcc0
def v22Pos : List Nat := [10,12,6,6,12,10,18,24,20,24,18,20]
def v22Neg : List Nat := [8,8,2,4,4,2,2,8,4,16,16,16]
def v22Mask : Nat := fullMask 12
def v22Base : List Decor := [(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,1133,100),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,2334,280),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,691,131),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,4032,3584)]
def v22Steps : List (Nat × Nat × Nat) := [(1,0,1),(1,0,2),(1,1,2),(1,4,5),(3,2,4),(3,3,7)]
def v22W : BT Decor := buildWiresBT 4 v22Base v22Steps
def v22AutoList : List (List (Nat × Nat)) := [[],[(3,4)],[(2,3)],[(2,4)],[(1,2)],[(1,3)],[(1,4)],[(3,4),(2,3)],[(3,4),(2,4)],[(3,4),(1,2)],[(2,3),(1,2)],[(2,4),(1,2)],[(2,3),(1,3)],[(3,4),(1,3)],[(2,4),(1,3)],[(2,4),(1,4)],[(3,4),(1,4)],[(2,3),(1,4)],[(3,4),(2,3),(1,2)],[(3,4),(2,4),(1,2)],[(3,4),(2,3),(1,3)],[(3,4),(2,4),(1,3)],[(3,4),(2,4),(1,4)],[(3,4),(2,3),(1,4)]]
def v22Autos : BT (List (Nat × Nat)) := btOfList 5 v22AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Pairs : goodPairs v22G v22Pos v22Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22BaseOk : ∀ x ∈ v22Base, faithful v22Pos v22Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22WOk : btAll (fun x => faithful v22Pos v22Neg x ∧ x.1 < 2^256) v22W := buildWiresBT_faithful v22BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v22G = v22G) v22Autos := btAll_ofList (autos_of (by decide +kernel))
def v22SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 2 0,4),some (subcubeFast 4 0,4),some (subcubeFast 8 0,4),some (subcubeFast 16 0,4)]
def v22Slices : BT (Option (Nat × Nat)) := btOfList 2 v22SliceList
def v22Specs : List PoolSpec := [(0,[]),(1,[]),(2,[]),(3,[])]
def v22Pools : BT (Option BoundPool) := buildPoolsBT 2 v22W v22R v22Slices v22Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Slice3 : Slice v22R v22G (subcubeFast 16 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v6R) (qGoal := v6G) (by decide +kernel) v6Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Slice2 : Slice v22R v22G (subcubeFast 8 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v12R) (qGoal := v12G) (by decide +kernel) v12Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Slice1 : Slice v22R v22G (subcubeFast 4 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v15R) (qGoal := v15G) (by decide +kernel) v15Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Slice0 : Slice v22R v22G (subcubeFast 2 0) 4 := slice_fast_direct (zDead := 0) (qRoots := v18R) (qGoal := v18G) (by decide +kernel) v18Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v22R v22G p.1 p.2) v22Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v22R v22G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v22Slice0) (forall_cons (fun _ h => by cases h; exact v22Slice1) (forall_cons (fun _ h => by cases h; exact v22Slice2) (forall_cons (fun _ h => by cases h; exact v22Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v22R v22G c) v22Pools := buildPoolsBT_sound v22SlicesOk
def v22Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v22G (3 - 1) xs.toFinset) v22Empty := trivial
def v22Block3_0 : List NodeSpec := [([3,4,5,6],[0,1],[0]),([0,1,2,9],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Test3_0 : checkNodesBT v22W v22G v22Mask v22Pools v22Autos v22Empty 3 v22Block3_0 = true := by decide +kernel
def v22Nodes3 : List NodeSpec := v22Block3_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Check3 : checkNodesBT v22W v22G v22Mask v22Pools v22Autos v22Empty 3 v22Nodes3 = true := v22Test3_0
def v22Bucket3 : BT (List (List Nat)) := buildBucketsBT v22W v22Nodes3
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Bucket3Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v22G 3 xs.toFinset) v22Bucket3 := buildBucketsBT_sound (by decide) v22Pairs v22WOk v22PoolsOk v22AutosOk v22EmptyOk v22Check3
def v22Block4_0 : List NodeSpec := [([1,2,3,4,5],[1,2],[0]),([0,1,2,3,7],[3],[0]),([0,1,2,3,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Test4_0 : checkNodesBT v22W v22G v22Mask v22Pools v22Autos v22Bucket3 4 v22Block4_0 = true := by decide +kernel
def v22Nodes4 : List NodeSpec := v22Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Check4 : checkNodesBT v22W v22G v22Mask v22Pools v22Autos v22Bucket3 4 v22Nodes4 = true := v22Test4_0
def v22Bucket4 : BT (List (List Nat)) := buildBucketsBT v22W v22Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v22G 4 xs.toFinset) v22Bucket4 := buildBucketsBT_sound (by decide) v22Pairs v22WOk v22PoolsOk v22AutosOk v22Bucket3Ok v22Check4
def v22Block5_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0,1,4,9])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Test5_0 : checkNodesBT v22W v22G v22Mask v22Pools v22Autos v22Bucket4 5 v22Block5_0 = true := by decide +kernel
def v22Nodes5 : List NodeSpec := v22Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Check5 : checkNodesBT v22W v22G v22Mask v22Pools v22Autos v22Bucket4 5 v22Nodes5 = true := v22Test5_0
def v22Bucket5 : BT (List (List Nat)) := buildBucketsBT v22W v22Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v22G 5 xs.toFinset) v22Bucket5 := buildBucketsBT_sound (by decide) v22Pairs v22WOk v22PoolsOk v22AutosOk v22Bucket4Ok v22Check5
def v22Block6_0 : List NodeSpec := [([0,1,2,3],[0,1,2,3],[0,2,3,5,6,14])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Test6_0 : checkNodesBT v22W v22G v22Mask v22Pools v22Autos v22Bucket5 6 v22Block6_0 = true := by decide +kernel
def v22Nodes6 : List NodeSpec := v22Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Check6 : checkNodesBT v22W v22G v22Mask v22Pools v22Autos v22Bucket5 6 v22Nodes6 = true := v22Test6_0
def v22Bucket6 : BT (List (List Nat)) := buildBucketsBT v22W v22Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v22G 6 xs.toFinset) v22Bucket6 := buildBucketsBT_sound (by decide) v22Pairs v22WOk v22PoolsOk v22AutosOk v22Bucket5Ok v22Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v22Bound : Lower v22R v22G 7 := lower_of_forestBT (essPairs := [(VAR 1,4,6),(VAR 2,2,6),(VAR 3,2,10),(VAR 4,2,18)]) (by decide +kernel) v22Bucket6Ok (by decide +kernel)
def v21R : List Nat := varsOf 31
def v21G : Nat := 0xeae8e8c0eae8e8c0eae8e8c0eae8e8c0eae8e8c0eae8e8c0eae8e8c0eae8e8c0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v21Bound : Lower v21R v21G 8 := lift_of (z := 0) (o := 1) (essPairs := [(VAR 0,10,11)]) (by decide +kernel) v22Bound
def v24R : List Nat := varsOf 15
def v24G : Nat := 0xea88ea88ea88ea88ea88ea88ea88ea88ea88ea88ea88ea88ea88ea88ea88ea88
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v24Bound : Lower v24R v24G 5 := lift_of (z := 0) (o := 4) (essPairs := [(VAR 2,10,14)]) (by decide +kernel) v4Bound
def v25R : List Nat := varsOf 15
def v25G : Nat := 0xeae8eae8eae8eae8eae8eae8eae8eae8eae8eae8eae8eae8eae8eae8eae8eae8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v25Bound : Lower v25R v25G 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,1,9)]) (by decide +kernel) v3Bound
def v26R : List Nat := varsOf 43
def v26G : Nat := 0xeeeeeeeeee88ee88eeeeeeeeee88ee88eeeeeeeeee88ee88eeeeeeeeee88ee88
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v26Bound : Lower v26R v26G 5 := lift_of (z := 8) (o := 0) (essPairs := [(VAR 3,1,9)]) (by decide +kernel) v9Bound
def v23R : List Nat := varsOf 47
def v23G : Nat := 0xeae8eae8ea88ea88eae8eae8ea88ea88eae8eae8ea88ea88eae8eae8ea88ea88
def v23Pos : List Nat := [9,14,9,13,14,9,37,37,3,37,14,38,3,41,3,35]
def v23Neg : List Nat := [8,12,10,12,6,1,5,36,2,33,10,6,1,33,0,33]
def v23Mask : Nat := fullMask 16
def v23Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0xf3ed,0xb260),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0xdd12,3348),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,3802,2266),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,9279,1039),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xaac0,0xa280)]
def v23Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(2,2,5),(1,3,5),(0,2,6),(3,3,6)]
def v23W : BT Decor := buildWiresBT 4 v23Base v23Steps
def v23AutoList : List (List (Nat × Nat)) := [[]]
def v23Autos : BT (List (Nat × Nat)) := btOfList 1 v23AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Pairs : goodPairs v23G v23Pos v23Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23BaseOk : ∀ x ∈ v23Base, faithful v23Pos v23Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23WOk : btAll (fun x => faithful v23Pos v23Neg x ∧ x.1 < 2^256) v23W := buildWiresBT_faithful v23BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v23G = v23G) v23Autos := btAll_ofList (autos_of (by decide +kernel))
def v23SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 4,5),some (subcubeFast 0 32,5),some (subcubeFast 8 0,5),some (subcubeFast 32 0,5)]
def v23Slices : BT (Option (Nat × Nat)) := btOfList 2 v23SliceList
def v23Specs : List PoolSpec := [(0,[]),(2,[]),(1,[]),(3,[])]
def v23Pools : BT (Option BoundPool) := buildPoolsBT 2 v23W v23R v23Slices v23Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Slice3 : Slice v23R v23G (subcubeFast 32 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v24R) (qGoal := v24G) (by decide +kernel) v24Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Slice2 : Slice v23R v23G (subcubeFast 8 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v13R) (qGoal := v13G) (by decide +kernel) v13Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Slice1 : Slice v23R v23G (subcubeFast 0 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v25R) (qGoal := v25G) (by decide +kernel) v25Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Slice0 : Slice v23R v23G (subcubeFast 0 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v26R) (qGoal := v26G) (by decide +kernel) v26Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v23R v23G p.1 p.2) v23Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v23R v23G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v23Slice0) (forall_cons (fun _ h => by cases h; exact v23Slice1) (forall_cons (fun _ h => by cases h; exact v23Slice2) (forall_cons (fun _ h => by cases h; exact v23Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v23R v23G c) v23Pools := buildPoolsBT_sound v23SlicesOk
def v23Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v23G (4 - 1) xs.toFinset) v23Empty := trivial
def v23Block4_0 : List NodeSpec := [([0,1,3,4,9],[],[0]),([0,1,2,4,10],[],[0]),([0,1,3,4,11],[],[0]),([0,1,2,4,12],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Test4_0 : checkNodesBT v23W v23G v23Mask v23Pools v23Autos v23Empty 4 v23Block4_0 = true := by decide +kernel
def v23Nodes4 : List NodeSpec := v23Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Check4 : checkNodesBT v23W v23G v23Mask v23Pools v23Autos v23Empty 4 v23Nodes4 = true := v23Test4_0
def v23Bucket4 : BT (List (List Nat)) := buildBucketsBT v23W v23Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v23G 4 xs.toFinset) v23Bucket4 := buildBucketsBT_sound (by decide) v23Pairs v23WOk v23PoolsOk v23AutosOk v23EmptyOk v23Check4
def v23Block5_0 : List NodeSpec := [([0,1,2,3,4,5],[0,1,2,3],[0]),([0,1,2,3,4,6],[0,1,2,3],[0]),([0,1,2,3,4,7],[],[0]),([0,1,2,3,4,8],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Test5_0 : checkNodesBT v23W v23G v23Mask v23Pools v23Autos v23Bucket4 5 v23Block5_0 = true := by decide +kernel
def v23Nodes5 : List NodeSpec := v23Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Check5 : checkNodesBT v23W v23G v23Mask v23Pools v23Autos v23Bucket4 5 v23Nodes5 = true := v23Test5_0
def v23Bucket5 : BT (List (List Nat)) := buildBucketsBT v23W v23Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v23G 5 xs.toFinset) v23Bucket5 := buildBucketsBT_sound (by decide) v23Pairs v23WOk v23PoolsOk v23AutosOk v23Bucket4Ok v23Check5
def v23Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Test6_0 : checkNodesBT v23W v23G v23Mask v23Pools v23Autos v23Bucket5 6 v23Block6_0 = true := by decide +kernel
def v23Nodes6 : List NodeSpec := v23Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Check6 : checkNodesBT v23W v23G v23Mask v23Pools v23Autos v23Bucket5 6 v23Nodes6 = true := v23Test6_0
def v23Bucket6 : BT (List (List Nat)) := buildBucketsBT v23W v23Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v23G 6 xs.toFinset) v23Bucket6 := buildBucketsBT_sound (by decide) v23Pairs v23WOk v23PoolsOk v23AutosOk v23Bucket5Ok v23Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v23Bound : Lower v23R v23G 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 2,10,14),(VAR 3,1,9),(VAR 5,5,37)]) (by decide +kernel) v23Bucket6Ok (by decide +kernel)
def v28R : List Nat := varsOf 43
def v28G : Nat := 0xeecceeccee88ee88eecceeccee88ee88eecceeccee88ee88eecceeccee88ee88
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v28Bound : Lower v28R v28G 5 := lift_of (z := 32) (o := 0) (essPairs := [(VAR 5,2,34)]) (by decide +kernel) v4Bound
def v27R : List Nat := varsOf 59
def v27G : Nat := 0xeeeeeeccee88ee88eeeeeeccee88ee88eeeeeeccee88ee88eeeeeeccee88ee88
def v27Pos : List Nat := [9,10,34,10,9,25,41,3,26,34,34,3,25,41,49,49,19,19,3]
def v27Neg : List Nat := [8,8,33,2,1,24,40,2,24,2,32,1,17,33,17,33,18,17,0]
def v27Mask : Nat := fullMask 19
def v27Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x7f8f1,0x2f814),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x70f8e,0x10288),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x317b,355),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0x3d120,0x35120),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0xe644,0xa444)]
def v27Steps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,1),(2,0,1),(3,0,1),(1,2,5),(1,4,5),(3,2,6),(3,4,6)]
def v27W : BT Decor := buildWiresBT 4 v27Base v27Steps
def v27AutoList : List (List (Nat × Nat)) := [[]]
def v27Autos : BT (List (Nat × Nat)) := btOfList 1 v27AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Pairs : goodPairs v27G v27Pos v27Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27BaseOk : ∀ x ∈ v27Base, faithful v27Pos v27Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27WOk : btAll (fun x => faithful v27Pos v27Neg x ∧ x.1 < 2^256) v27W := buildWiresBT_faithful v27BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v27G = v27G) v27Autos := btAll_ofList (autos_of (by decide +kernel))
def v27SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 16,5),some (subcubeFast 8 0,5),some (subcubeFast 16 0,5),some (subcubeFast 32 16,4)]
def v27Slices : BT (Option (Nat × Nat)) := btOfList 2 v27SliceList
def v27Specs : List PoolSpec := [(1,[]),(0,[]),(2,[]),(3,[])]
def v27Pools : BT (Option BoundPool) := buildPoolsBT 2 v27W v27R v27Slices v27Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Slice3 : Slice v27R v27G (subcubeFast 32 16) 4 := slice_fast_direct (zDead := 0) (qRoots := v4R) (qGoal := v4G) (by decide +kernel) v4Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Slice2 : Slice v27R v27G (subcubeFast 16 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v28R) (qGoal := v28G) (by decide +kernel) v28Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Slice1 : Slice v27R v27G (subcubeFast 8 0) 5 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Slice0 : Slice v27R v27G (subcubeFast 0 16) 5 := slice_fast_direct (zDead := 0) (qRoots := v26R) (qGoal := v26G) (by decide +kernel) v26Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v27R v27G p.1 p.2) v27Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v27R v27G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v27Slice0) (forall_cons (fun _ h => by cases h; exact v27Slice1) (forall_cons (fun _ h => by cases h; exact v27Slice2) (forall_cons (fun _ h => by cases h; exact v27Slice3) (fun _ h => (List.not_mem_nil h).elim)))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v27R v27G c) v27Pools := buildPoolsBT_sound v27SlicesOk
def v27Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v27G (4 - 1) xs.toFinset) v27Empty := trivial
def v27Block4_0 : List NodeSpec := [([0,1,3,4,9],[],[0]),([0,1,2,3,10],[],[0]),([0,1,3,4,11],[],[0]),([0,1,2,3,12],[],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Test4_0 : checkNodesBT v27W v27G v27Mask v27Pools v27Autos v27Empty 4 v27Block4_0 = true := by decide +kernel
def v27Nodes4 : List NodeSpec := v27Block4_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Check4 : checkNodesBT v27W v27G v27Mask v27Pools v27Autos v27Empty 4 v27Nodes4 = true := v27Test4_0
def v27Bucket4 : BT (List (List Nat)) := buildBucketsBT v27W v27Nodes4
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Bucket4Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v27G 4 xs.toFinset) v27Bucket4 := buildBucketsBT_sound (by decide) v27Pairs v27WOk v27PoolsOk v27AutosOk v27EmptyOk v27Check4
def v27Block5_0 : List NodeSpec := [0x39140083f,0x39180083f,0x25c0043f,0x2600043f].map (unpack6node 5 4 2 1)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Test5_0 : checkNodesBT v27W v27G v27Mask v27Pools v27Autos v27Bucket4 5 v27Block5_0 = true := by decide +kernel
def v27Nodes5 : List NodeSpec := v27Block5_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Check5 : checkNodesBT v27W v27G v27Mask v27Pools v27Autos v27Bucket4 5 v27Nodes5 = true := v27Test5_0
def v27Bucket5 : BT (List (List Nat)) := buildBucketsBT v27W v27Nodes5
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Bucket5Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v27G 5 xs.toFinset) v27Bucket5 := buildBucketsBT_sound (by decide) v27Pairs v27WOk v27PoolsOk v27AutosOk v27Bucket4Ok v27Check5
def v27Block6_0 : List NodeSpec := [([0,1,2,3,4],[0,1,2,3],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Test6_0 : checkNodesBT v27W v27G v27Mask v27Pools v27Autos v27Bucket5 6 v27Block6_0 = true := by decide +kernel
def v27Nodes6 : List NodeSpec := v27Block6_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Check6 : checkNodesBT v27W v27G v27Mask v27Pools v27Autos v27Bucket5 6 v27Nodes6 = true := v27Test6_0
def v27Bucket6 : BT (List (List Nat)) := buildBucketsBT v27W v27Nodes6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Bucket6Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v27G 6 xs.toFinset) v27Bucket6 := buildBucketsBT_sound (by decide) v27Pairs v27WOk v27PoolsOk v27AutosOk v27Bucket5Ok v27Check6
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v27Bound : Lower v27R v27G 7 := lower_of_forestBT (essPairs := [(VAR 0,2,3),(VAR 1,1,3),(VAR 3,1,9),(VAR 4,33,49),(VAR 5,2,34)]) (by decide +kernel) v27Bucket6Ok (by decide +kernel)
def v29R : List Nat := varsOf 61
def v29G : Nat := 0xfafafaf0faaafaa0fafafaf0faaafaa0fafafaf0faaafaa0fafafaf0faaafaa0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v29Bound : Lower v29R v29G 6 := lift_of (z := 48) (o := 0) (essPairs := [(VAR 4,1,17),(VAR 5,4,36)]) (by decide +kernel) v5Bound
def v30R : List Nat := varsOf 62
def v30G : Nat := 0xfffcfcc0ffccfcc0fffcfcc0ffccfcc0fffcfcc0ffccfcc0fffcfcc0ffccfcc0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v30Bound : Lower v30R v30G 8 := lift_of (z := 0) (o := 32) (essPairs := [(VAR 5,20,52)]) (by decide +kernel) v22Bound
def v0R : List Nat := varsOf 63
def v0G : Nat := 0xeae8e8c0ea88e880eae8e8c0ea88e880eae8e8c0ea88e880eae8e8c0ea88e880
def v0Pos : List Nat := [13,14,7,7,11,14,7,14,11,19,19,38,43,53,11,13,19,13,19,25,43,53,53,25,43,7,30,38,53,38,30,30,38,11,45,13,45]
def v0Neg : List Nat := [12,12,5,6,10,10,3,6,3,3,18,6,42,21,9,9,21,5,17,9,41,49,37,17,35,1,26,34,52,36,28,22,44,1,37,1,41]
def v0Mask : Nat := fullMask 37
def v0Base : List Decor := [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,0x1e13fff75d,0x1e03ffe344),(0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,0x3ef155ffe,0x8d001ff8),(0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,0x1dfe62a8ef,0x5f043288f),(0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,0x1ec59ad1b3,0x114418d033),(0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,0xd4ed2600,0xd4a52400),(0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,0x1539703800,0x1539701000)]
def v0Steps : List (Nat × Nat × Nat) := [(0,1,2),(3,1,2),(1,1,3),(2,1,3),(2,2,3),(0,0,8)]
def v0W : BT Decor := buildWiresBT 4 v0Base v0Steps
def v0AutoList : List (List (Nat × Nat)) := [[]]
def v0Autos : BT (List (Nat × Nat)) := btOfList 1 v0AutoList
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Pairs : goodPairs v0G v0Pos v0Neg := goodPairs_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0BaseOk : ∀ x ∈ v0Base, faithful v0Pos v0Neg x ∧ x.1 < 2^256 := base_of (by decide +kernel)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0WOk : btAll (fun x => faithful v0Pos v0Neg x ∧ x.1 < 2^256) v0W := buildWiresBT_faithful v0BaseOk
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0AutosOk : btAll (fun sw => swapsValid sw = true ∧ permWord sw v0G = v0G) v0Autos := btAll_ofList (autos_of (by decide +kernel))
def v0SliceList : List (Option (Nat × Nat)) := [some (subcubeFast 0 1,8),some (subcubeFast 0 2,6),some (subcubeFast 0 4,7),some (subcubeFast 0 16,7),some (subcubeFast 0 32,8),some (subcubeFast 0 40,5),some (subcubeFast 2 0,6),some (subcubeFast 2 1,5),some (subcubeFast 4 32,5),some (subcubeFast 4 33,4),some (subcubeFast 8 0,7),some (subcubeFast 8 4,5),some (subcubeFast 16 0,8),some (subcubeFast 32 0,8)]
def v0Slices : BT (Option (Nat × Nat)) := btOfList 4 v0SliceList
def v0Specs : List PoolSpec := [0x0,0x9010,0x6,0x7,0x2,0x1,0x901a,0x901c,0x9014,0x901d,0xa,0x5,0xc,0x3,0xd,0x4,0x9c10,0x9,0x9c1a,0x9c1c,0x9c14,0x9c1d,0xd410,0x8,0xd412,0xd41c,0xd414,0xd41d,0xd810,0xd812,0xd81c,0xd814,0xd81d,0xe810,0xb,0xe81c,0xe814,0xe81d].map (unpack6pool 4 2)
def v0Pools : BT (Option BoundPool) := buildPoolsBT 6 v0W v0R v0Slices v0Specs
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice13 : Slice v0R v0G (subcubeFast 32 0) 8 := slice_fast_direct (zDead := 0) (qRoots := v1R) (qGoal := v1G) (by decide +kernel) v1Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice12 : Slice v0R v0G (subcubeFast 16 0) 8 := slice_fast_direct (zDead := 0) (qRoots := v7R) (qGoal := v7G) (by decide +kernel) v7Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice11 : Slice v0R v0G (subcubeFast 8 4) 5 := slice_fast_direct (zDead := 0) (qRoots := v8R) (qGoal := v8G) (by decide +kernel) v8Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice10 : Slice v0R v0G (subcubeFast 8 0) 7 := slice_fast_direct (zDead := 0) (qRoots := v10R) (qGoal := v10G) (by decide +kernel) v10Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice9 : Slice v0R v0G (subcubeFast 4 33) 4 := slice_fast_direct (zDead := 0) (qRoots := v15R) (qGoal := v15G) (by decide +kernel) v15Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice8 : Slice v0R v0G (subcubeFast 4 32) 5 := slice_fast_direct (zDead := 0) (qRoots := v16R) (qGoal := v16G) (by decide +kernel) v16Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice7 : Slice v0R v0G (subcubeFast 2 1) 5 := slice_fast_direct (zDead := 0) (qRoots := v17R) (qGoal := v17G) (by decide +kernel) v17Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice6 : Slice v0R v0G (subcubeFast 2 0) 6 := slice_fast_direct (zDead := 0) (qRoots := v19R) (qGoal := v19G) (by decide +kernel) v19Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice5 : Slice v0R v0G (subcubeFast 0 40) 5 := slice_fast_direct (zDead := 0) (qRoots := v20R) (qGoal := v20G) (by decide +kernel) v20Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice4 : Slice v0R v0G (subcubeFast 0 32) 8 := slice_fast_direct (zDead := 0) (qRoots := v21R) (qGoal := v21G) (by decide +kernel) v21Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice3 : Slice v0R v0G (subcubeFast 0 16) 7 := slice_fast_direct (zDead := 0) (qRoots := v23R) (qGoal := v23G) (by decide +kernel) v23Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice2 : Slice v0R v0G (subcubeFast 0 4) 7 := slice_fast_direct (zDead := 0) (qRoots := v27R) (qGoal := v27G) (by decide +kernel) v27Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice1 : Slice v0R v0G (subcubeFast 0 2) 6 := slice_fast_direct (zDead := 0) (qRoots := v29R) (qGoal := v29G) (by decide +kernel) v29Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Slice0 : Slice v0R v0G (subcubeFast 0 1) 8 := slice_fast_direct (zDead := 0) (qRoots := v30R) (qGoal := v30G) (by decide +kernel) v30Bound
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0SlicesOk : btAll (fun o => ∀ p, o = some p → Slice v0R v0G p.1 p.2) v0Slices := btAll_ofList (P := fun (o : Option (Nat × Nat)) => ∀ p, o = some p → Slice v0R v0G p.1 p.2) (forall_cons (fun _ h => by cases h; exact v0Slice0) (forall_cons (fun _ h => by cases h; exact v0Slice1) (forall_cons (fun _ h => by cases h; exact v0Slice2) (forall_cons (fun _ h => by cases h; exact v0Slice3) (forall_cons (fun _ h => by cases h; exact v0Slice4) (forall_cons (fun _ h => by cases h; exact v0Slice5) (forall_cons (fun _ h => by cases h; exact v0Slice6) (forall_cons (fun _ h => by cases h; exact v0Slice7) (forall_cons (fun _ h => by cases h; exact v0Slice8) (forall_cons (fun _ h => by cases h; exact v0Slice9) (forall_cons (fun _ h => by cases h; exact v0Slice10) (forall_cons (fun _ h => by cases h; exact v0Slice11) (forall_cons (fun _ h => by cases h; exact v0Slice12) (forall_cons (fun _ h => by cases h; exact v0Slice13) (fun _ h => (List.not_mem_nil h).elim)))))))))))))))
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0PoolsOk : btAll (fun o => ∀ c, o = some c → ValidPool v0R v0G c) v0Pools := buildPoolsBT_sound v0SlicesOk
def v0Empty : BT (List (List Nat)) := BT.empty
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0EmptyOk : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G (7 - 1) xs.toFinset) v0Empty := trivial
def v0Block7_0 : List NodeSpec := [([0,1,2,3,4,5,11],[0,2,4,5,10,12,13,14,15,22,23],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test7_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 7 v0Block7_0 = true := by decide +kernel
def v0Nodes7 : List NodeSpec := v0Block7_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check7 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Empty 7 v0Nodes7 = true := v0Test7_0
def v0Bucket7 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes7
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket7Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 7 xs.toFinset) v0Bucket7 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0EmptyOk v0Check7
def v0Block8_0 : List NodeSpec := [0x1e71a61651240e30a2061020300407f,0xaa89a48a079c69859428803803c7f,0x36d32c2eb1e71a6142880400387f,0x40fbceb8b9e71a6142881840480407f,0x12c91c509e71a61650a20405003c7f].map (unpack6node 6 4 6 1)
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test8_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Block8_0 = true := by decide +kernel
def v0Nodes8 : List NodeSpec := v0Block8_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check8 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket7 8 v0Nodes8 = true := v0Test8_0
def v0Bucket8 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes8
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket8Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 8 xs.toFinset) v0Bucket8 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket7Ok v0Check8
def v0Block9_0 : List NodeSpec := [([0,1,2,3,4,5],[0,4,10,12,14,15],[0])]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Test9_0 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Block9_0 = true := by decide +kernel
def v0Nodes9 : List NodeSpec := v0Block9_0
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Check9 : checkNodesBT v0W v0G v0Mask v0Pools v0Autos v0Bucket8 9 v0Nodes9 = true := v0Test9_0
def v0Bucket9 : BT (List (List Nat)) := buildBucketsBT v0W v0Nodes9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bucket9Ok : btAll (fun bk => ∀ xs ∈ bk, Impossible v0G 9 xs.toFinset) v0Bucket9 := buildBucketsBT_sound (by decide) v0Pairs v0WOk v0PoolsOk v0AutosOk v0Bucket8Ok v0Check9
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
lemma v0Bound : Lower v0R v0G 10 := lower_of_forestBT (essPairs := [(VAR 0,6,7),(VAR 1,5,7),(VAR 2,3,7),(VAR 3,3,11),(VAR 4,3,19),(VAR 5,6,38)]) (by decide +kernel) v0Bucket9Ok (by decide +kernel)

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def sample (r : Row) (i : Fin 6) := r.val.testBit i.val
theorem lower (s : Nat) (has : HasCircuitSize 6 MixedCase.fn s) : 11 ≤ s := by
  obtain ⟨C,fan,sz,ev⟩ := has
  by_contra! small
  have cnt := circuit_lower_on_samples (f:=MixedCase.fn) v0R v0G false (by decide) (by decide)
    (by decide) (by decide) sample (by decide +kernel) (by decide +kernel) v0Bound fan ev
  change 10 ≤ C.gates.countP isBin at cnt
  have len : C.gates.length ≤ s := sz
  have le := List.countP_le_length (l:=C.gates) (p:=isBin)
  have all := List.countP_eq_length.mp (show C.gates.countP isBin=C.gates.length by omega)
  have mono : Monotone2 C := by
    intro gate hg
    obtain ⟨allowed,arity⟩ := fan gate hg
    have op := all gate hg
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at allowed
    rcases allowed with a|a|a
    · exact ⟨Or.inl a,arity⟩
    · exact ⟨Or.inr a,arity⟩
    · simp [isBin,a] at op
  exact (Nat.not_lt_of_ge ((MixedCase.monoLower C mono ev).trans sz)) small

end GraphWideHeader
end PEqualNP.Outside.V_meta_78562__k11_aux

theorem PEqualNP.Outside.V_meta_78562__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927035114738215040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927035114738215040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := ⟨PEqualNP.Outside.V_meta_78562__k11_aux.MixedCase.upper, PEqualNP.Outside.V_meta_78562__k11_aux.GraphWideHeader.lower⟩
