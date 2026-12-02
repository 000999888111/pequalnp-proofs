import Mathlib.GroupTheory.Perm.List
import Mathlib.Tactic

namespace PEqualNP.Outside.L_pcx_738_aux

open scoped Classical

inductive W (p q k b : ℕ)
  | x : Fin p → W p q k b
  | y : Fin q → W p q k b
  | l : Fin k → W p q k b
  | r : Fin b → W p q k b
  | a : W p q k b
  | dl : W p q k b
  | dr : W p q k b
  deriving DecidableEq, Fintype

variable {p q k b m : ℕ}

structure Data (p q k b m : ℕ) where
  L : Fin k
  R : Fin b
  D : Finset (Fin m)
  I : Finset (Fin p)
  T : Finset (Fin q)
  U : Fin m → Finset (Fin p)
  V : Fin m → Finset (Fin q)
  lh : Fin m → Fin k
  rh : Fin m → Fin b
  lne : ∀ h, h ∉ D → lh h ≠ L
  rne : ∀ h, h ∈ D → rh h ≠ R
  linj : ∀ h j, h ∉ D → j ∉ D → lh h = lh j → h = j
  rinj : ∀ h j, h ∈ D → j ∈ D → rh h = rh j → h = j
  iu : ∀ h i, i ∈ U h → (i ∈ I ↔ h ∈ D)
  tv : ∀ h j, j ∈ V h → (j ∈ T ↔ h ∈ D)

variable (B : Data p q k b m)
open W

inductive Active (X : Finset (Fin p)) (Y : Finset (Fin q)) : W p q k b → W p q k b → Prop
  | loop (w) (h : w ≠ a) : Active X Y w w
  | startR : Active X Y a (r B.R)
  | endL : Active X Y (l B.L) a
  | fP (i) (hi : i ∈ X) (hI : i ∈ B.I) : Active X Y a (x i)
  | bP (i) (hi : i ∈ X) (hI : i ∉ B.I) : Active X Y (x i) a
  | fQ (j) (hj : j ∈ Y) (hT : j ∈ B.T) : Active X Y (y j) (l B.L)
  | bQ (j) (hj : j ∈ Y) (hT : j ∉ B.T) : Active X Y (r B.R) (y j)
  | fU (h i) (hh : h ∈ B.D) (hi : i ∈ B.U h) : Active X Y (x i) (r (B.rh h))
  | bU (h i) (hh : h ∉ B.D) (hi : i ∈ B.U h) : Active X Y (l (B.lh h)) (x i)
  | fV (h j) (hh : h ∈ B.D) (hj : j ∈ B.V h) : Active X Y (r (B.rh h)) (y j)
  | bV (h j) (hh : h ∉ B.D) (hj : j ∈ B.V h) : Active X Y (y j) (l (B.lh h))

def height : W p q k b → ℕ
  | a => 0
  | dl => 0
  | dr => 0
  | x i => if i ∈ B.I then 2 else 4
  | y j => if j ∈ B.T then 4 else 2
  | l v => if v = B.L then 5 else 3
  | r v => if v = B.R then 1 else 3

theorem rises {X Y} {u v : W p q k b} (e : Active B X Y u v)
    (hn : u ≠ v) (hv : v ≠ a) : height B u < height B v := by
  cases e with
  | loop w h => exact (hn rfl).elim
  | startR => simp [height]
  | endL => exact (hv rfl).elim
  | fP i hi hI => simp [height, hI]
  | bP i hi hI => exact (hv rfl).elim
  | fQ j hj hT => simp [height, hT]
  | bQ j hj hT => simp [height, hT]
  | fU h i hh hi => simp [height, B.rne h hh, (B.iu h i hi).2 hh]
  | bU h i hh hi => simp [height, B.lne h hh, mt (B.iu h i hi).1 hh]
  | fV h j hh hj => simp [height, B.rne h hh, (B.tv h j hj).2 hh]
  | bV h j hh hj => simp [height, B.lne h hh, mt (B.tv h j hj).1 hh]

theorem fixed_outside {X Y} (σ : Equiv.Perm (W p q k b))
    (hh : ∀ w, Active B X Y w (σ w))
    (S : Set (W p q k b)) (ha : a ∈ S)
    (hS : ∀ w, σ w ∈ S ↔ w ∈ S) :
    ∀ w ∉ S, σ w = w := by
  intro w
  induction h : height B w using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    intro hw
    by_contra hne
    let v := σ.symm w
    have hv : σ v = w := σ.apply_symm_apply w
    have hvS : v ∉ S := by simpa [← hS v, hv] using hw
    have hvw : v ≠ w := by intro e; exact hne (e ▸ hv)
    have hlt : height B v < n := by
      rw [← h]
      exact rises B (hv ▸ hh v) hvw (by intro e; exact hw (e ▸ ha))
    exact hvw ((ih _ hlt v rfl hvS).symm.trans hv)


theorem a_next {X Y} {v : W p q k b} (e : Active B X Y a v) :
    v = r B.R ∨ ∃ i, i ∈ X ∧ i ∈ B.I ∧ v = x i := by
  cases e with
  | loop _ h => exact (h rfl).elim
  | startR => exact .inl rfl
  | fP i hi hI => exact .inr ⟨i,hi,hI,rfl⟩

theorem x_next {X Y} {i : Fin p} {v : W p q k b} (e : Active B X Y (x i) v)
    (hne : v ≠ x i) :
    (i ∈ X ∧ i ∉ B.I ∧ v = a) ∨ ∃ h, h ∈ B.D ∧ i ∈ B.U h ∧ v = r (B.rh h) := by
  cases e with
  | loop _ _ => exact (hne rfl).elim
  | bP _ hi hI => exact .inl ⟨hi,hI,rfl⟩
  | fU h _ hh hi => exact .inr ⟨h,hh,hi,rfl⟩

theorem y_next {X Y} {j : Fin q} {v : W p q k b} (e : Active B X Y (y j) v)
    (hne : v ≠ y j) :
    (j ∈ Y ∧ j ∈ B.T ∧ v = l B.L) ∨ ∃ h, h ∉ B.D ∧ j ∈ B.V h ∧ v = l (B.lh h) := by
  cases e with
  | loop _ _ => exact (hne rfl).elim
  | fQ _ hj hT => exact .inl ⟨hj,hT,rfl⟩
  | bV h _ hh hj => exact .inr ⟨h,hh,hj,rfl⟩

theorem r_next {X Y} {c : Fin b} {v : W p q k b} (e : Active B X Y (r c) v)
    (hne : v ≠ r c) :
    (c = B.R ∧ ∃ j, j ∈ Y ∧ j ∉ B.T ∧ v = y j) ∨
      ∃ h j, h ∈ B.D ∧ j ∈ B.V h ∧ B.rh h = c ∧ v = y j := by
  cases e with
  | loop _ _ => exact (hne rfl).elim
  | bQ j hj hT => exact .inl ⟨rfl,j,hj,hT,rfl⟩
  | fV h j hh hj => exact .inr ⟨h,j,hh,hj,rfl,rfl⟩

theorem l_next {X Y} {c : Fin k} {v : W p q k b} (e : Active B X Y (l c) v)
    (hne : v ≠ l c) :
    (c = B.L ∧ v = a) ∨
      ∃ h i, h ∉ B.D ∧ i ∈ B.U h ∧ B.lh h = c ∧ v = x i := by
  cases e with
  | loop _ _ => exact (hne rfl).elim
  | endL => exact .inl ⟨rfl,rfl⟩
  | bU h i hh hi => exact .inr ⟨h,i,hh,hi,rfl,rfl⟩

abbrev Path (X : Finset (Fin p)) (Y : Finset (Fin q)) :=
  Σ h : Fin m, {i // i ∈ X ∩ B.U h} × {j // j ∈ Y ∩ B.V h}

abbrev trail (c : Path B X Y) : List (W p q k b) :=
  if c.1 ∈ B.D then [a,x c.2.1,r (B.rh c.1),y c.2.2,l B.L]
  else [a,r B.R,y c.2.2,l (B.lh c.1),x c.2.1]

theorem trail_nodup (c : Path B X Y) : (trail B c).Nodup := by
  dsimp [trail]
  split <;> simp

private theorem five {α : Type*} [DecidableEq α] {a u v w z : α}
    (hn : ([a,u,v,w,z] : List α).Nodup) :
    let e := ([a,u,v,w,z] : List α).formPerm
    e a = u ∧ e u = v ∧ e v = w ∧ e w = z ∧ e z = a := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact List.formPerm_apply_lt_getElem _ hn 0 (by simp)
  · exact List.formPerm_apply_lt_getElem _ hn 1 (by simp)
  · exact List.formPerm_apply_lt_getElem _ hn 2 (by simp)
  · exact List.formPerm_apply_lt_getElem _ hn 3 (by simp)
  · exact List.formPerm_cons_concat_apply_last a z [u,v,w]

private theorem match_five {X Y} (σ : Equiv.Perm (W p q k b))
    (hh : ∀ w, Active B X Y w (σ w)) {u v w z : W p q k b}
    (hn : ([a,u,v,w,z] : List (W p q k b)).Nodup)
    (h0 : σ a = u) (h1 : σ u = v) (h2 : σ v = w) (h3 : σ w = z) (h4 : σ z = a) :
    σ = ([a,u,v,w,z] : List (W p q k b)).formPerm := by
  let S : Set (W p q k b) := {t | t ∈ ([a,u,v,w,z] : List (W p q k b))}
  let e := ([a,u,v,w,z] : List (W p q k b)).formPerm
  obtain ⟨e0,e1,e2,e3,e4⟩ := five hn
  have he (t : W p q k b) (ht : t ∈ S) : σ t = e t := by
    simp only [S, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with (rfl|rfl|rfl|rfl|rfl) <;> first | exact h0.trans e0.symm | exact h1.trans e1.symm | exact h2.trans e2.symm | exact h3.trans e3.symm | exact h4.trans e4.symm
  have hclosed (t : W p q k b) : σ t ∈ S ↔ t ∈ S := by
    refine ⟨?_,fun h => (he t h).symm ▸ List.formPerm_apply_mem_of_mem h⟩
    intro ht
    let u := e.symm (σ t)
    have eu : e u = σ t := e.apply_symm_apply (σ t)
    have hu : u ∈ S := List.mem_of_formPerm_apply_mem (eu.symm ▸ ht)
    exact (σ.injective ((he u hu).trans eu)) ▸ hu
  ext t
  by_cases h : t ∈ S
  · exact he t h
  · rw [fixed_outside B σ hh S (by simp [S]) hclosed t h, List.formPerm_apply_of_notMem h]

theorem follows {X Y} (σ : Equiv.Perm (W p q k b))
    (hh : ∀ w, Active B X Y w (σ w)) :
    ∃ c : Path B X Y, σ = (trail B c).formPerm := by
  have moved {u v} (e : σ u = v) (hne : u ≠ v) : σ v ≠ v :=
    fun z => hne (σ.injective (e.trans z.symm))
  rcases a_next B (hh a) with h0 | ⟨i,hi,hI,h0⟩
  · have noR := moved h0 (by simp)
    rcases r_next B (hh (r B.R)) noR with ⟨_,j,hj,hT,h1⟩ | ⟨h,j,hd,hv,eq,h1⟩
    · rcases y_next B (hh (y j)) (moved h1 (by simp)) with ⟨_,hT',_⟩ | ⟨h,hd,hv,h2⟩
      · exact (hT hT').elim
      · rcases l_next B (hh (l (B.lh h))) (moved h2 (by simp)) with ⟨eq,_⟩ | ⟨h',i,hd',hu,eq,h3⟩
        · exact (B.lne h hd eq).elim
        · have e := B.linj h' h hd' hd eq
          subst h'
          rcases x_next B (hh (x i)) (moved h3 (by simp)) with ⟨hi,_,h4⟩ | ⟨h',hd',hu',_⟩
          · refine ⟨⟨h,⟨i,Finset.mem_inter.mpr ⟨hi,hu⟩⟩,⟨j,Finset.mem_inter.mpr ⟨hj,hv⟩⟩⟩,?_⟩
            simp only [trail, ite_eq_right hd]
            exact match_five B σ hh (by simp) h0 h1 h2 h3 h4
          · exact (hd ((B.iu h i hu).1 ((B.iu h' i hu').2 hd'))).elim
    · exact (B.rne h hd eq).elim
  · rcases x_next B (hh (x i)) (moved h0 (by simp)) with ⟨_,hI',_⟩ | ⟨h,hd,hu,h1⟩
    · exact (hI' hI).elim
    · rcases r_next B (hh (r (B.rh h))) (moved h1 (by simp)) with ⟨eq,_⟩ | ⟨h',j,hd',hv,eq,h2⟩
      · exact (B.rne h hd eq).elim
      · have e := B.rinj h' h hd' hd eq
        subst h'
        rcases y_next B (hh (y j)) (moved h2 (by simp)) with ⟨hj,_,h3⟩ | ⟨h',hd',hv',_⟩
        · rcases l_next B (hh (l B.L)) (moved h3 (by simp)) with ⟨_,h4⟩ | ⟨h',i',hd',hu',eq,_⟩
          · refine ⟨⟨h,⟨i,Finset.mem_inter.mpr ⟨hi,hu⟩⟩,⟨j,Finset.mem_inter.mpr ⟨hj,hv⟩⟩⟩,?_⟩
            simp only [trail, ite_eq_left hd]
            exact match_five B σ hh (by simp) h0 h1 h2 h3 h4
          · exact (B.lne h' hd' eq).elim
        · exact (hd' ((B.tv h' j hv').1 ((B.tv h j hv).2 hd))).elim


private theorem path_moves (c : Path B X Y) :
    ∀ w, Active B X Y w ((trail B c).formPerm w) := by
  rcases c with ⟨h,⟨i,hi⟩,⟨j,hj⟩⟩
  obtain ⟨hiX,hiU⟩ := Finset.mem_inter.mp hi
  obtain ⟨hjY,hjV⟩ := Finset.mem_inter.mp hj
  intro w
  by_cases hd : h ∈ B.D
  · simp only [trail, ite_eq_left hd]
    have nd : ([a,x i,r (B.rh h),y j,l B.L] : List (W p q k b)).Nodup := by simp
    obtain ⟨e0,e1,e2,e3,e4⟩ := five nd
    by_cases hw : w ∈ ([a,x i,r (B.rh h),y j,l B.L] : List (W p q k b))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with (rfl|rfl|rfl|rfl|rfl)
      · rw [e0]; exact .fP i hiX ((B.iu h i hiU).2 hd)
      · rw [e1]; exact .fU h i hd hiU
      · rw [e2]; exact .fV h j hd hjV
      · rw [e3]; exact .fQ j hjY ((B.tv h j hjV).2 hd)
      · rw [e4]; exact .endL
    · rw [List.formPerm_apply_of_notMem hw]
      exact .loop w (by intro e; subst w; exact hw (by simp))
  · simp only [trail, ite_eq_right hd]
    have nd : ([a,r B.R,y j,l (B.lh h),x i] : List (W p q k b)).Nodup := by simp
    obtain ⟨e0,e1,e2,e3,e4⟩ := five nd
    by_cases hw : w ∈ ([a,r B.R,y j,l (B.lh h),x i] : List (W p q k b))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with (rfl|rfl|rfl|rfl|rfl)
      · rw [e0]; exact .startR
      · rw [e1]; exact .bQ j hjY (mt (B.tv h j hjV).1 hd)
      · rw [e2]; exact .bV h j hd hjV
      · rw [e3]; exact .bU h i hd hiU
      · rw [e4]; exact .bP i hiX (mt (B.iu h i hiU).1 hd)
    · rw [List.formPerm_apply_of_notMem hw]
      exact .loop w (by intro e; subst w; exact hw (by simp))

private theorem path_inj :
    Function.Injective (fun c : Path B X Y => (trail B c).formPerm) := by
  rintro ⟨h,⟨i,hi⟩,⟨j,hj⟩⟩ ⟨h',⟨i',hi'⟩,⟨j',hj'⟩⟩ ee
  have atfn (w : W p q k b) := DFunLike.congr_fun ee w
  by_cases hd : h ∈ B.D <;> by_cases hd' : h' ∈ B.D
  · simp only [trail, ite_eq_left hd, ite_eq_left hd'] at atfn
    obtain ⟨e0,e1,e2,_,_⟩ := five (a:=a) (u:=x i) (v:=r (B.rh h)) (w:=y j) (z:=l B.L) (by simp)
    obtain ⟨f0,f1,f2,_,_⟩ := five (a:=a) (u:=x i') (v:=r (B.rh h')) (w:=y j') (z:=l B.L) (by simp)
    have ei : i = i' := by simpa only [e0,f0,W.x.injEq] using atfn a
    subst i'
    have eh : h=h' := B.rinj h h' hd hd' (by simpa only [e1,f1,W.r.injEq] using atfn (x i))
    subst h'
    have ej : j=j' := by simpa only [e2,f2,W.y.injEq] using atfn (r (B.rh h))
    subst j'
    rfl
  · simp only [trail, ite_eq_left hd, ite_eq_right hd'] at atfn
    obtain ⟨e0,_,_,_,_⟩ := five (a:=a) (u:=x i) (v:=r (B.rh h)) (w:=y j) (z:=l B.L) (by simp)
    obtain ⟨f0,_,_,_,_⟩ := five (a:=a) (u:=r B.R) (v:=y j') (w:=l (B.lh h')) (z:=x i') (by simp)
    simpa only [e0,f0,reduceCtorEq] using atfn a
  · simp only [trail, ite_eq_right hd, ite_eq_left hd'] at atfn
    obtain ⟨e0,_,_,_,_⟩ := five (a:=a) (u:=r B.R) (v:=y j) (w:=l (B.lh h)) (z:=x i) (by simp)
    obtain ⟨f0,_,_,_,_⟩ := five (a:=a) (u:=x i') (v:=r (B.rh h')) (w:=y j') (z:=l B.L) (by simp)
    simpa only [e0,f0,reduceCtorEq] using atfn a
  · simp only [trail, ite_eq_right hd, ite_eq_right hd'] at atfn
    obtain ⟨_,e1,e2,e3,_⟩ := five (a:=a) (u:=r B.R) (v:=y j) (w:=l (B.lh h)) (z:=x i) (by simp)
    obtain ⟨_,f1,f2,f3,_⟩ := five (a:=a) (u:=r B.R) (v:=y j') (w:=l (B.lh h')) (z:=x i') (by simp)
    have ej : j=j' := by simpa only [e1,f1,W.y.injEq] using atfn (r B.R)
    subst j'
    have eh : h=h' := B.linj h h' hd hd' (by simpa only [e2,f2,W.l.injEq] using atfn (y j))
    subst h'
    have ei : i=i' := by simpa only [e3,f3,W.x.injEq] using atfn (l (B.lh h))
    subst i'
    rfl

noncomputable def pathEquiv (X : Finset (Fin p)) (Y : Finset (Fin q)) :
    Path B X Y ≃ {σ : Equiv.Perm (W p q k b) // ∀ w, Active B X Y w (σ w)} :=
  Equiv.ofBijective (fun c => ⟨(trail B c).formPerm,path_moves B c⟩) <| by
    refine ⟨fun c d he => path_inj B (congrArg Subtype.val he), ?_⟩
    rintro ⟨σ,hh⟩
    obtain ⟨c,hc⟩ := follows B σ hh
    exact ⟨c,Subtype.ext hc.symm⟩


private def widthEquiv :
  W p q k b ≃ (Fin p ⊕ Fin q ⊕ Fin k ⊕ Fin b ⊕ Unit ⊕ Unit ⊕ Unit) where
  toFun
    | x i => .inl i
    | y j => .inr (.inl j)
    | l j => .inr (.inr (.inl j))
    | r j => .inr (.inr (.inr (.inl j)))
    | a => .inr (.inr (.inr (.inr (.inl ()))))
    | dl => .inr (.inr (.inr (.inr (.inr (.inl ())))))
    | dr => .inr (.inr (.inr (.inr (.inr (.inr ())))))
  invFun
    | .inl i => x i
    | .inr (.inl j) => y j
    | .inr (.inr (.inl j)) => l j
    | .inr (.inr (.inr (.inl j))) => r j
    | .inr (.inr (.inr (.inr (.inl ())))) => a
    | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => dl
    | .inr (.inr (.inr (.inr (.inr (.inr ()))))) => dr
  left_inv w := by cases w <;> rfl
  right_inv w := by rcases w with i|j|i|j|⟨⟩|⟨⟩|⟨⟩ <;> rfl

private theorem width : Fintype.card (W p q k b) = p+q+k+b+3 := by
  rw [Fintype.card_congr widthEquiv]
  simp
  omega

private abbrev IX := Σ h : Fin m, {i // i ∈ B.U h}
private abbrev IY := Σ h : Fin m, {j // j ∈ B.V h}

private abbrev FI :=
  ({w : W p q k b // w ≠ a}) ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Fin k ⊕
  ({v : Fin b // v ≠ B.R}) ⊕ IX B ⊕ IY B

private def arc : FI B → W p q k b × W p q k b
  | .inl w => (w,w)
  | .inr (.inl _) => (a,r B.R)
  | .inr (.inr (.inl _)) => (l B.L,a)
  | .inr (.inr (.inr (.inl _))) => (dl,l B.L)
  | .inr (.inr (.inr (.inr (.inl c)))) => (dr,l c)
  | .inr (.inr (.inr (.inr (.inr (.inl c))))) => (dl,r c)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h,i⟩)))))) =>
      if h ∈ B.D then (x i,r (B.rh h)) else (l (B.lh h),x i)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h,j⟩)))))) =>
      if h ∈ B.D then (r (B.rh h),y j) else (y j,l (B.lh h))

private theorem arc_inj : Function.Injective (arc B) := by
  rintro (⟨w,hw⟩|⟨⟩|⟨⟩|⟨⟩|c|⟨c,hc⟩|⟨h,⟨i,hi⟩⟩|⟨h,⟨j,hj⟩⟩)
    (⟨w',hw'⟩|⟨⟩|⟨⟩|⟨⟩|c'|⟨c',hc'⟩|⟨h',⟨i',hi'⟩⟩|⟨h',⟨j',hj'⟩⟩) e <;>
    simp only [arc] at e <;>
    try split at e <;> try split at e <;>
    simp_all
  all_goals first
    | grind [Data.linj, Data.rinj]
    | rename_i h₁ h₂
      omega

private noncomputable def back : Finset (W p q k b × W p q k b) :=
  Finset.univ.image (arc B)

private def swP (i : Fin p) : W p q k b × W p q k b :=
  if i∈B.I then (a,x i) else (x i,a)

private def swQ (j : Fin q) : W p q k b × W p q k b :=
  if j∈B.T then (y j,l B.L) else (r B.R,y j)

private theorem swP_inj : Function.Injective (swP B) := by
  intro i i' e
  simp only [swP] at e
  split at e <;> split at e <;> simp_all

private theorem swQ_inj : Function.Injective (swQ B) := by
  intro j j' e
  simp only [swQ] at e
  split at e <;> split at e <;> simp_all

private theorem back_card : (back B).card =
    p+q+2*(k+b)+4+∑ h, ((B.U h).card+(B.V h).card) := by
  rw [back, Finset.card_image_of_injective _ (arc_inj B), Finset.card_univ]
  simp only [FI,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin, Fintype.card_sigma,
    Fintype.card_coe, Finset.sum_add_distrib]
  have h1 : Fintype.card {w : W p q k b // w ≠ a} = Fintype.card (W p q k b) - 1 := by
    simpa using Fintype.card_subtype_compl (fun w : W p q k b => w = a)
  have h2 : Fintype.card {v : Fin b // v ≠ B.R} = b - 1 := by
    simpa using Fintype.card_subtype_compl (fun v : Fin b => v = B.R)
  rw [h1,h2,width]
  have := B.R.isLt
  omega

private theorem back_loop (w : W p q k b) (hw : w ≠ a) : (w,w) ∈ back B :=
  Finset.mem_image.mpr ⟨.inl ⟨w,hw⟩,Finset.mem_univ _,rfl⟩


private def Cset : Finset (W p q k b) := (Finset.univ.image x) ∪ {a,dl}
private def Jset : Finset (W p q k b) := insert dr (Finset.univ.image y)
private def Aset : Finset (W p q k b) := Cset ∪ (Finset.univ.image l)
private def Sset : Finset (W p q k b) := (Finset.univ.image l) ∪ (Finset.univ.image r)

private theorem part : Disjoint (Cset : Finset (W p q k b)) Jset := by
  apply Finset.disjoint_left.mpr
  intro w
  cases w <;> simp [Cset,Jset]

private theorem shared : (Sset : Finset (W p q k b)) = Finset.univ \ (Cset ∪ Jset) := by
  ext w
  cases w <;> simp [Cset,Jset,Sset]

private theorem ccard : (Cset : Finset (W p q k b)).card = p+2 := by
  have h : (Cset : Finset (W p q k b)) =
      (Finset.univ.image x) ∪ {a,dl} := by
    ext w
    cases w <;> simp [Cset]
  rw [h,Finset.card_union_of_disjoint,Finset.card_image_of_injective _ (by
    intro i j e
    simpa using e)]
  · simp
  · apply Finset.disjoint_left.mpr
    intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    simp

private theorem acard : (Aset : Finset (W p q k b)).card = (Cset : Finset (W p q k b)).card + k := by
  have h : (Aset : Finset (W p q k b)) = Cset ∪ (Finset.univ.image l) := by
    ext w
    cases w <;> simp [Cset,Aset]
  rw [h,Finset.card_union_of_disjoint,Finset.card_image_of_injective _ (by
    intro i j e
    simpa using e)]
  · simp
  · apply Finset.disjoint_left.mpr
    intro w hw hl
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
    simpa [Cset] using hw

private theorem scard : (Sset : Finset (W p q k b)).card = k+b := by
  have h : (Sset : Finset (W p q k b)) = (Finset.univ.image l) ∪ (Finset.univ.image r) := by
    ext w
    cases w <;> simp [Sset]
  rw [h,Finset.card_union_of_disjoint,Finset.card_image_of_injective _ (by
    intro i j e
    simpa using e),Finset.card_image_of_injective _ (by
    intro i j e
    simpa using e)]
  · simp
  · apply Finset.disjoint_left.mpr
    intro w hw hl
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
    simpa using hw

private def LP : Finset (W p q k b × W p q k b) := Aset.product (Cset ∪ Sset)

private def RP : Finset (W p q k b × W p q k b) :=
  (Finset.univ \ Aset).product (Jset ∪ Sset)

private theorem parea (i : Fin p) : swP B i ∈ LP := by
  unfold swP
  split <;> simp [LP,Aset,Cset,Sset]

private theorem qarea (j : Fin q) : swQ B j ∈ RP := by
  unfold swQ
  split <;> simp [RP,Aset,Cset,Jset,Sset]

private theorem barea (t : FI B) : arc B t ∈ LP ∪ RP := by
  rcases t with (⟨w,hw⟩|⟨⟩|⟨⟩|⟨⟩|c|⟨c,hc⟩|⟨h,⟨i,hi⟩⟩|⟨h,⟨j,hj⟩⟩) <;> simp only [arc]
  · cases w <;> simp [LP,RP,Aset,Cset,Jset,Sset]
  all_goals try split
  all_goals simp [LP,RP,Aset,Cset,Jset,Sset]

private theorem pdisj (t : FI B) (i : Fin p) : arc B t ≠ swP B i := by
  rcases t with (⟨w,hw⟩|⟨⟩|⟨⟩|⟨⟩|c|⟨c,hc⟩|⟨h,⟨i',hi⟩⟩|⟨h,⟨j,hj⟩⟩) <;>
    simp only [arc,swP] <;> split <;> try split <;> simp_all
  all_goals grind

private theorem qdisj (t : FI B) (j : Fin q) : arc B t ≠ swQ B j := by
  rcases t with (⟨w,hw⟩|⟨⟩|⟨⟩|⟨⟩|c|⟨c,hc⟩|⟨h,⟨i,hi⟩⟩|⟨h,⟨j',hj⟩⟩) <;>
    simp only [arc,swQ] <;> split <;> try split <;> simp_all
  all_goals grind [Data.rne,Data.lne]

private theorem shared_taps (v : W p q k b) (hv : v ∈ Sset) :
    (∃ u ∈ Aset, (u,v) ∈ back B) ∧ (∃ u ∉ Aset, (u,v) ∈ back B) := by
  cases v <;> simp [Sset] at hv
  case l c =>
    refine ⟨⟨l c, by simp [Aset,Cset], back_loop B _ (by simp)⟩, ⟨dr,by simp [Aset,Cset],?_⟩⟩
    exact Finset.mem_image.mpr ⟨.inr (.inr (.inr (.inr (.inl c)))),Finset.mem_univ _,rfl⟩
  case r c =>
    refine ⟨?_,⟨r c,by simp [Aset,Cset],back_loop B _ (by simp)⟩⟩
    by_cases h : c = B.R
    · subst c
      exact ⟨a,by simp [Aset,Cset],Finset.mem_image.mpr ⟨.inr (.inl ()),Finset.mem_univ _,rfl⟩⟩
    · exact ⟨dl,by simp [Aset,Cset],Finset.mem_image.mpr
        ⟨.inr (.inr (.inr (.inr (.inr (.inl ⟨c,h⟩))))),Finset.mem_univ _,rfl⟩⟩


private noncomputable def board (X : Finset (Fin p)) (Y : Finset (Fin q)) :=
  back B ∪ (X.image (swP B) ∪ Y.image (swQ B))

private theorem back_act {u v : W p q k b} (hb : (u,v) ∈ back B) :
    Active B X Y u v ∨ u = dl ∨ u = dr := by
  obtain ⟨t,_,e⟩ := Finset.mem_image.mp hb
  rcases t with (⟨w,hw⟩|⟨⟩|⟨⟩|⟨⟩|c|⟨c,hc⟩|⟨h,⟨i,hi⟩⟩|⟨h,⟨j,hj⟩⟩) <;> simp only [arc] at e
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact .inl (.loop w hw)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact .inl .startR
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact .inl .endL
  · exact .inr (.inl (congrArg Prod.fst e).symm)
  · exact .inr (.inr (congrArg Prod.fst e).symm)
  · exact .inr (.inl (congrArg Prod.fst e).symm)
  · split at e
    next hd => obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact .inl (.fU h i hd hi)
    next hd => obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact .inl (.bU h i hd hi)
  · split at e
    next hd => obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact .inl (.fV h j hd hj)
    next hd => obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact .inl (.bV h j hd hj)

private theorem board_act {u v : W p q k b} (h : (u,v) ∈ board B X Y) :
    Active B X Y u v ∨ u = dl ∨ u = dr := by
  rcases Finset.mem_union.mp h with h|h
  · exact back_act B h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
    unfold swP at e
    split at e
    next hh => obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact .inl (.fP i hi hh)
    next hh => obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact .inl (.bP i hi hh)
  · obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h
    unfold swQ at e
    split at e
    next hh => obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact .inl (.fQ j hj hh)
    next hh => obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact .inl (.bQ j hj hh)

private theorem into_dead {u v : W p q k b} (h : (u,v) ∈ board B X Y)
    (dead : v = dl ∨ v = dr) : u = v := by
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨t,_,e⟩ := Finset.mem_image.mp h
    rcases t with (⟨w,hw⟩|⟨⟩|⟨⟩|⟨⟩|c|⟨c,hc⟩|⟨h,⟨i,hi⟩⟩|⟨h,⟨j,hj⟩⟩) <;> simp only [arc] at e
    all_goals try split at e
    all_goals rcases dead with rfl|rfl <;> simp_all <;> grind
  · rcases Finset.mem_union.mp h with h|h
    · obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
      unfold swP at e
      split at e <;> rcases dead with rfl|rfl <;> simp_all
    · obtain ⟨j,hj,e⟩ := Finset.mem_image.mp h
      unfold swQ at e
      split at e <;> rcases dead with rfl|rfl <;> simp_all

private theorem active_board {u v : W p q k b} (h : Active B X Y u v) :
    (u,v) ∈ board B X Y := by
  have fix (t : FI B) : arc B t ∈ board B X Y :=
    Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩))
  have px (i : Fin p) (hi : i ∈ X) : swP B i ∈ board B X Y :=
    Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨i,hi,rfl⟩))))
  have qy (j : Fin q) (hj : j ∈ Y) : swQ B j ∈ board B X Y :=
    Finset.mem_union.mpr (.inr (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨j,hj,rfl⟩))))
  cases h with
  | loop _ hw => exact fix (.inl ⟨_,hw⟩)
  | startR => exact fix (.inr (.inl ()))
  | endL => exact fix (.inr (.inr (.inl ())))
  | fP i hi hh => simpa [swP,hh] using px i hi
  | bP i hi hh => simpa [swP,hh] using px i hi
  | fQ j hj hh => simpa [swQ,hh] using qy j hj
  | bQ j hj hh => simpa [swQ,hh] using qy j hj
  | fU h i hh hi =>
    simpa [arc,hh] using fix (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h,⟨i,hi⟩⟩)))))))
  | bU h i hh hi =>
    simpa [arc,hh] using fix (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h,⟨i,hi⟩⟩)))))))
  | fV h j hh hj =>
    simpa [arc,hh] using fix (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h,⟨j,hj⟩⟩)))))))
  | bV h j hh hj =>
    simpa [arc,hh] using fix (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h,⟨j,hj⟩⟩)))))))

private theorem match_iff (X : Finset (Fin p)) (Y : Finset (Fin q))
    (σ : Equiv.Perm (W p q k b)) :
    (∀ u, (u,σ u) ∈ board B X Y) ↔ ∀ u, Active B X Y u (σ u) := by
  refine ⟨?_, fun h u => active_board B (h u)⟩
  intro h
  have deadFix (v : W p q k b) (dead : v = dl ∨ v = dr) : σ v = v := by
    obtain ⟨u,hu⟩ := σ.surjective v
    have huv := into_dead B (hu ▸ h u) dead
    rwa [huv] at hu
  intro u
  rcases board_act B (h u) with t | d
  · exact t
  · have e := deadFix u d
    rw [e]
    exact .loop u (by rcases d with rfl|rfl <;> simp)

private theorem countBoard (X : Finset (Fin p)) (Y : Finset (Fin q)) :
    (Finset.univ.filter (fun σ : Equiv.Perm (W p q k b) =>
      ∀ u, (u,σ u) ∈ board B X Y)).card =
      ∑ h, (X ∩ B.U h).card * (Y ∩ B.V h).card := by
  classical
  rw [← Fintype.card_coe]
  let S : Finset (Equiv.Perm (W p q k b)) :=
    Finset.univ.filter (fun σ => ∀ u, (u,σ u) ∈ board B X Y)
  change Fintype.card (↥S) = _
  let f : (↥S) ≃ {σ : Equiv.Perm (W p q k b) // ∀ u, Active B X Y u (σ u)} :=
    Equiv.subtypeEquivRight (fun σ => by simpa [S,Finset.mem_filter] using match_iff B X Y σ)
  exact (Fintype.card_congr (f.trans (pathEquiv B X Y).symm)).trans (by
    simp only [Path, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe])


private theorem renamed_prod {α β : Type*} (e : α ≃ β) (S T : Finset α) :
    (S.product T).map (e.prodCongr e).toEmbedding =
      (S.map e.toEmbedding).product (T.map e.toEmbedding) := by
  ext ⟨x,y⟩
  simp [Finset.mem_map_equiv]

private theorem renamed_image {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (e : β ≃ γ) (f : α → β) (S : Finset α) :
    (S.image f).map e.toEmbedding = S.image (fun t => e (f t)) := by
  ext u
  simp only [Finset.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨v,⟨t,ht,rfl⟩,h⟩
    exact ⟨t,ht,h⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨f t,⟨t,ht,rfl⟩,rfl⟩

private theorem count_rename {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (E : Finset (α × α)) :
    (Finset.univ.filter (fun σ : Equiv.Perm β =>
      ∀ u, (u,σ u) ∈ E.map (e.prodCongr e).toEmbedding)).card =
    (Finset.univ.filter (fun σ : Equiv.Perm α => ∀ u, (u,σ u) ∈ E)).card := by
  classical
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  symm
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv e.permCongr ?_
  intro σ
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h v
    obtain ⟨u,rfl⟩ := e.surjective v
    simpa [Finset.mem_map_equiv] using h u
  · intro h u
    simpa [Finset.mem_map_equiv] using h (e u)

set_option maxHeartbeats 1800000 in
private theorem placeInFin (H : k+b = s) :
    let n := p+q+s+3
    ∃ (A C J : Finset (Fin n)) (F : Finset (Fin n × Fin n))
      (P : Fin p → Fin n × Fin n) (Q : Fin q → Fin n × Fin n),
      let S := Finset.univ \ (C ∪ J)
      let left := A.product (C ∪ S)
      let right := (Finset.univ \ A).product (J ∪ S)
      Disjoint C J ∧ S.card = s ∧ A.card = C.card+k ∧
      Function.Injective P ∧ Function.Injective Q ∧
      Finset.univ.image P ⊆ left ∧ Finset.univ.image Q ⊆ right ∧
      F ⊆ left ∪ right ∧ Disjoint F (Finset.univ.image P ∪ Finset.univ.image Q) ∧
      (∀ j ∈ S, (∃ i ∈ A, (i,j) ∈ F) ∧ (∃ i ∉ A, (i,j) ∈ F)) ∧
      F.card = p+q+2*s+4+(∑ h, ((B.U h).card+(B.V h).card)) ∧
      (∃ (a : Equiv.Perm (Fin n)) (t : Fin n), ∀ i, i ≠ t → (i,a i) ∈ F) ∧
      ∀ (X : Finset (Fin p)) (Y : Finset (Fin q)),
        (Finset.univ.filter (fun a : Equiv.Perm (Fin n) =>
          ∀ i, (i,a i) ∈ F ∪ (X.image P ∪ Y.image Q))).card =
            ∑ h, (X ∩ B.U h).card * (Y ∩ B.V h).card := by
  classical
  let e : W p q k b ≃ Fin (p+q+s+3) := Fintype.equivFinOfCardEq (by rw [width]; omega)
  let e₂ := e.prodCongr e
  refine ⟨Aset.map e.toEmbedding,Cset.map e.toEmbedding,Jset.map e.toEmbedding,
    (back B).map e₂.toEmbedding,(fun i => e₂ (swP B i)),(fun j => e₂ (swQ B j)),?_⟩
  have hS : (Finset.univ \ (Cset.map e.toEmbedding ∪ Jset.map e.toEmbedding)) =
      Sset.map e.toEmbedding := by
    rw [shared,Finset.map_sdiff, Finset.map_union,Finset.map_univ_equiv]
  have hL : (Aset.map e.toEmbedding).product (Cset.map e.toEmbedding ∪ Sset.map e.toEmbedding) =
      LP.map e₂.toEmbedding := by
    rw [← Finset.map_union, ← renamed_prod]
    rfl
  have hR : (Finset.univ \ Aset.map e.toEmbedding).product
      (Jset.map e.toEmbedding ∪ Sset.map e.toEmbedding) = RP.map e₂.toEmbedding := by
    rw [← Finset.map_univ_equiv e, ← Finset.map_sdiff, ← Finset.map_union,← renamed_prod]
    rfl
  have hp (X : Finset (Fin p)) : X.image (fun i => e₂ (swP B i)) =
      (X.image (swP B)).map e₂.toEmbedding := (renamed_image _ _ _).symm
  have hq (Y : Finset (Fin q)) : Y.image (fun j => e₂ (swQ B j)) =
      (Y.image (swQ B)).map e₂.toEmbedding := (renamed_image _ _ _).symm
  dsimp only
  rw [hS,hL,hR]
  refine ⟨(Finset.disjoint_map _).2 part, ?_, ?_, e₂.injective.comp (swP_inj B),
    e₂.injective.comp (swQ_inj B),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Finset.card_map,scard,H]
  · simpa only [Finset.card_map] using (acard (p:=p) (q:=q) (k:=k) (b:=b))
  · rw [hp]
    exact Finset.map_subset_map.mpr (fun z hz => by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz; exact parea B i)
  · rw [hq]
    exact Finset.map_subset_map.mpr (fun z hz => by
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz; exact qarea B j)
  · rw [← Finset.map_union]
    exact Finset.map_subset_map.mpr (fun z hz => by
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hz; exact barea B t)
  · rw [hp,hq,← Finset.map_union,Finset.disjoint_map]
    apply Finset.disjoint_left.mpr
    intro edge he1 he2
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp he1
    rcases Finset.mem_union.mp he2 with h|h
    · obtain ⟨i,_,hei⟩ := Finset.mem_image.mp h; exact pdisj B t i hei.symm
    · obtain ⟨j,_,hej⟩ := Finset.mem_image.mp h; exact qdisj B t j hej.symm
  · intro v hv
    obtain ⟨w,rfl⟩ := e.surjective v
    have hv' : w ∈ Sset := by simpa [Finset.mem_map_equiv] using hv
    obtain ⟨⟨u,hu,hw⟩,⟨u',hu',hw'⟩⟩ := shared_taps B w hv'
    refine ⟨⟨e u, ?_,?_⟩,⟨e u',?_,?_⟩⟩
    · exact Finset.mem_map_of_mem e.toEmbedding hu
    · exact Finset.mem_map_of_mem e₂.toEmbedding hw
    · simpa [Finset.mem_map_equiv] using hu'
    · exact Finset.mem_map_of_mem e₂.toEmbedding hw'
  · rw [Finset.card_map,back_card,H]
  · refine ⟨Equiv.refl _,e a,?_⟩
    intro i hi
    obtain ⟨w,rfl⟩ := e.surjective i
    exact Finset.mem_map_of_mem e₂.toEmbedding
      (back_loop B w (fun he => hi (congrArg e he)))
  · intro X Y
    rw [hp,hq,← Finset.map_union,← Finset.map_union]
    convert (count_rename e (board B X Y)).trans (countBoard B X Y) using 1
    congr 1
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl

end PEqualNP.Outside.L_pcx_738_aux

open PEqualNP.Outside.L_pcx_738_aux in
theorem PEqualNP.Outside.L_pcx_738 :
  letI : ∀ P : Prop, Decidable P := Classical.propDecidable
  ∀ (p q s k r : Nat) (D : Finset (Fin r)) (I : Finset (Fin p)) (T : Finset (Fin q))
    (U : Fin r → Finset (Fin p)) (V : Fin r → Finset (Fin q)),
    k ≤ s → D.card + 1 ≤ s-k → (Finset.univ \ D).card + 1 ≤ k →
    (∀ h, (∀ i ∈ U h, i ∈ I ↔ h ∈ D) ∧ (∀ j ∈ V h, j ∈ T ↔ h ∈ D)) →
    let n := p+q+s+3
    ∃ (A C J : Finset (Fin n)) (F : Finset (Fin n × Fin n))
      (P : Fin p → Fin n × Fin n) (Q : Fin q → Fin n × Fin n),
      let S := Finset.univ \ (C ∪ J)
      let left := A.product (C ∪ S)
      let right := (Finset.univ \ A).product (J ∪ S)
      Disjoint C J ∧ S.card = s ∧ A.card = C.card+k ∧
      Function.Injective P ∧ Function.Injective Q ∧
      Finset.univ.image P ⊆ left ∧ Finset.univ.image Q ⊆ right ∧
      F ⊆ left ∪ right ∧ Disjoint F (Finset.univ.image P ∪ Finset.univ.image Q) ∧
      (∀ j ∈ S, (∃ i ∈ A, (i,j) ∈ F) ∧ (∃ i ∉ A, (i,j) ∈ F)) ∧
      F.card = p+q+2*s+4+(∑ h, ((U h).card+(V h).card)) ∧
      (∃ (a : Equiv.Perm (Fin n)) (t : Fin n), ∀ i, i ≠ t → (i,a i) ∈ F) ∧
      ∀ (X : Finset (Fin p)) (Y : Finset (Fin q)),
        (Finset.univ.filter (fun a : Equiv.Perm (Fin n) =>
          ∀ i, (i,a i) ∈ F ∪ (X.image P ∪ Y.image Q))).card =
            ∑ h, (X ∩ U h).card * (Y ∩ V h).card := by
  classical
  intro p q s k m D I T U V hk hf hg hx
  let b := s-k
  let L : Fin k := ⟨0, by omega⟩
  let R : Fin b := ⟨0, by dsimp [b]; omega⟩
  have hl : Fintype.card (↥(Finset.univ \ D : Finset (Fin m))) ≤
      Fintype.card {v : Fin k // v ≠ L} := by
    rw [Fintype.card_coe]
    have e : Fintype.card {v : Fin k // v ≠ L} = k-1 := by
      simpa using Fintype.card_subtype_compl (fun v : Fin k => v = L)
    rw [e]
    simp only [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin] at hg ⊢
    omega
  have hr : Fintype.card (↥D) ≤ Fintype.card {v : Fin b // v ≠ R} := by
    rw [Fintype.card_coe]
    have e : Fintype.card {v : Fin b // v ≠ R} = b-1 := by
      simpa using Fintype.card_subtype_compl (fun v : Fin b => v = R)
    rw [e]
    dsimp [b]
    omega
  obtain ⟨fL⟩ := Function.Embedding.nonempty_of_card_le hl
  obtain ⟨fR⟩ := Function.Embedding.nonempty_of_card_le hr
  let B : PEqualNP.Outside.L_pcx_738_aux.Data p q k b m :=
    { L := L, R := R, D := D, I := I, T := T, U := U, V := V
      lh := fun h => if hh : h ∉ D then
        (fL ⟨h, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hh⟩⟩).val else L
      rh := fun h => if hh : h ∈ D then (fR ⟨h,hh⟩).val else R
      lne := by
        intro h hh
        simp only [dite_eq_left hh]
        exact (fL ⟨h,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hh⟩⟩).property
      rne := by
        intro h hh
        simp only [dite_eq_left hh]
        exact (fR ⟨h,hh⟩).property
      linj := by
        intro h j hh hj eq
        simp only [dite_eq_left hh,dite_eq_left hj] at eq
        exact congrArg Subtype.val (fL.injective (Subtype.ext eq))
      rinj := by
        intro h j hh hj eq
        simp only [dite_eq_left hh,dite_eq_left hj] at eq
        exact congrArg Subtype.val (fR.injective (Subtype.ext eq))
      iu := fun h i hi => (hx h).1 i hi
      tv := fun h j hj => (hx h).2 j hj }
  obtain ⟨A,C,J,F,P,Q,h⟩ := PEqualNP.Outside.L_pcx_738_aux.placeInFin (s:=s) B (Nat.add_sub_of_le hk)
  refine ⟨A,C,J,F,P,Q,?_⟩
  dsimp only [B] at h ⊢
  convert! h using 35 <;> try exact Subsingleton.elim _ _ <;> try rfl
