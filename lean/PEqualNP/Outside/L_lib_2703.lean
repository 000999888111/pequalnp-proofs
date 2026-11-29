import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace PEqualNP.Outside.L_lib_2703

variable {n : Nat} {G : SimpleGraph (Fin n)}

lemma walkInfo (F : Fin n → Int) (edge : ∀ a b, G.Adj a b → |F a-F b| = 1)
    {a b : Fin n} (W : G.Walk a b) :
    |F a-F b| ≤ (W.length : Int) ∧ (F a-F b-(W.length : Int)) % 2 = 0 := by
  induction W with
  | nil => simp
  | @cons a b c e W ih =>
    have he := (abs_eq (by decide : (0 : Int) ≤ 1)).1 (edge a b e)
    have h₁ := abs_le.mp ih.1
    have h₂ := ih.2
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, abs_le]
    omega

lemma metricInfo (conn : G.Connected) (F : Fin n → Int)
    (edge : ∀ a b, G.Adj a b → |F a-F b| = 1) (a b : Fin n) :
    |F a-F b| ≤ (G.dist a b : Int) ∧ (F a-F b-(G.dist a b : Int)) % 2 = 0 := by
  obtain ⟨W,hw⟩ := conn.exists_walk_length_eq_dist a b
  simpa only [hw] using walkInfo F edge W

lemma sideEdge (side : Fin n → Bool) (col : ∀ a b, G.Adj a b → side a ≠ side b) :
    ∀ a b, G.Adj a b → |((side a).toNat : Int)-(side b).toNat| = 1 := by
  intro a b hab
  have ne := col a b hab
  cases e : side a <;> cases f : side b <;> simp_all

lemma extend (conn : G.Connected) (side : Fin n → Bool)
    (col : ∀ a b, G.Adj a b → side a ≠ side b) (P : Finset (Fin n)) (hne : P.Nonempty)
    (hside : ∀ a ∈ P, side a = false) (w : Fin n → Int) (evenW : ∀ a ∈ P, w a % 2 = 0)
    (compat : ∀ a ∈ P, ∀ b ∈ P, w b ≤ w a + (G.dist a b : Int)) :
    ∃ H : Fin n → Int, (∀ a b, G.Adj a b → |H a-H b| = 1) ∧ ∀ a ∈ P, H a = w a := by
  classical
  let H := fun v => P.inf' hne (fun i => w i + (G.dist i v : Int))
  have att (a : Fin n) : ∃ i ∈ P, H a = w i + (G.dist i a : Int) :=
    Finset.exists_mem_eq_inf' hne _
  have par (a : Fin n) : (H a - (side a).toNat) % 2 = 0 := by
    obtain ⟨i,hi,eqn⟩ := att a
    have d := (metricInfo conn (fun v => ((side v).toNat : Int)) (sideEdge side col) i a).2
    simp only [hside i hi, Bool.toNat_false, Nat.cast_zero, zero_sub] at d
    have := evenW i hi
    omega
  have lip (a b : Fin n) (ab : G.Adj a b) : H b ≤ H a + 1 := by
    obtain ⟨i,hi,eqn⟩ := att a
    have tr : G.dist i b ≤ G.dist i a + G.dist a b := conn.dist_triangle
    rw [SimpleGraph.dist_eq_one_iff_adj.2 ab] at tr
    have hh : H b ≤ w i + (G.dist i b : Int) := Finset.inf'_le _ hi
    omega
  refine ⟨H,?_,?_⟩
  · intro a b hab
    have l := lip a b hab
    have r := lip b a hab.symm
    have pa := par a
    have pb := par b
    have ne := col a b hab
    apply (abs_eq (by decide : (0 : Int) ≤ 1)).2
    cases e : side a <;> cases f : side b <;> simp [e,f] at ne pa pb <;> omega
  · intro a ha
    apply le_antisymm
    · have h : H a ≤ w a + (G.dist a a : Int) := Finset.inf'_le _ ha
      simpa using h
    · apply Finset.le_inf'
      intro b hb
      exact compat b hb a ha

def level (z : Bool) (p : Prop) [Decidable p] : Int := if z then 6 else if p then 0 else 12

lemma levelBound (x y : Bool) (A B : Prop) [Decidable A] [Decidable B] (d : Nat)
    (hs : d < 6 → x = y) (hl : d < 12 → x = false → y = false → (A ↔ B)) :
    level y B ≤ level x A + d := by
  cases x <;> cases y <;> by_cases ha : A <;> by_cases hb : B <;> simp_all [level] <;> omega

lemma levelSame {x y : Bool} (A B : Prop) [Decidable A] [Decidable B]
    (he : x = y) (h : x = false → y = false → (A ↔ B)) : level x A = level y B := by
  subst y; cases x <;> by_cases ha : A <;> by_cases hb : B <;> simp_all [level]

lemma levelDiff {x y : Bool} (A B : Prop) [Decidable A] [Decidable B]
    (h : x ≠ y) : |level x A-level y B| = 6 := by
  cases x <;> cases y <;> by_cases ha : A <;> by_cases hb : B <;> simp_all [level] <;> decide

end PEqualNP.Outside.L_lib_2703

theorem PEqualNP.Outside.L_lib_2703 : (∀ n q : Nat, ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool)
    (P : Finset (Fin n)) (s m t : Fin n) (u v : Fin q → Fin n),
  G.Connected → (∀ a b, G.Adj a b → side a ≠ side b) →
  (∀ a ∈ P, side a = false) → s ∈ P → m ∈ P → t ∈ P →
  (∀ e, u e ∈ P ∧ v e ∈ P) →
  ∀ (zero unit : Fin q → Bool) (bit : Fin n → Bool),
    (∃ (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3) (left right : Fin 3),
      (∀ a, H a % 3 = ((f a).val : Int)) ∧
      (∀ a b, G.Adj a b → |H a - H b| = 1) ∧
      (∀ a ∈ P, f a = 0 ∧ ((H a - H s) / 6) % 2 = (if bit a then 1 else 0)) ∧
      H m - H s = 6 ∧ H t - H m = 6 ∧
      left ≠ f s ∧ left ≠ f m ∧ right ≠ f m ∧ right ≠ f t ∧
      ∀ e, mid e ≠ f (u e) ∧ mid e ≠ f (v e) ∧
        ((zero e = true ∧ H (v e) = H (u e)) ∨
         (unit e = true ∧ |H (v e) - H (u e)| = 6))) ↔
    bit s = false ∧ bit m = true ∧ bit t = false ∧
    (∀ a ∈ P, ∀ b ∈ P, G.dist a b < 6 → bit a = bit b) ∧
    (∀ e, (bit (u e) = bit (v e) ∧ zero e = true) ∨
          (bit (u e) ≠ bit (v e) ∧ unit e = true)) ∧
    ∃ S : Finset (Fin n), s ∈ S ∧ t ∉ S ∧
      ∀ a ∈ P, ∀ b ∈ P, bit a = false → bit b = false →
        (G.dist a b < 12 ∨ ∃ e, (u e = a ∧ v e = b) ∨ (u e = b ∧ v e = a)) →
        (a ∈ S ↔ b ∈ S)) := by
  classical
  intro n q G side P s m t u v conn col sides hs hm ht uv zero unit bit
  constructor
  · rintro ⟨H,f,mid,left,right,hf,hedge,hpin,hm6,ht6,_,_,_,_,hw⟩
    let k := fun a => (H a-H s)/6
    have twice (a b : Fin n) (ha : a ∈ P) (hb : b ∈ P) : (H a-H b) % 2 = 0 := by
      have h := (PEqualNP.Outside.L_lib_2703.metricInfo conn H hedge a b).2
      have d := (PEqualNP.Outside.L_lib_2703.metricInfo conn (fun i => ((side i).toNat : Int))
        (PEqualNP.Outside.L_lib_2703.sideEdge side col) a b).2
      simp only [sides a ha,sides b hb,Bool.toNat_false,Nat.cast_zero,sub_zero] at d
      omega
    have coord (a : Fin n) (ha : a ∈ P) : H a = H s+6*k a := by
      have h₁ := hf a; have h₂ := hf s
      rw [(hpin a ha).1] at h₁; rw [(hpin s hs).1] at h₂
      have h₃ := twice a s ha hs
      change H a % 3 = 0 at h₁; change H s % 3 = 0 at h₂
      dsimp [k]; omega
    have tag (a : Fin n) (ha : a ∈ P) : k a % 2 = (bit a).toNat := by
      have h := (hpin a ha).2
      cases e : bit a <;> simpa [k,e] using h
    have equalTag (a b : Fin n) (ha : a ∈ P) (hb : b ∈ P) (e : H a = H b) : bit a = bit b := by
      have x := tag a ha; have y := tag b hb
      dsimp [k] at x y; rw [e] at x
      have eqn : ((bit a).toNat : Int) = (bit b).toNat := x.symm.trans y
      cases ea : bit a <;> cases eb : bit b <;> simp [ea,eb] at eqn ⊢
    have small (a b : Fin n) (ha : a ∈ P) (hb : b ∈ P) : |H a-H b| < 6 → H a = H b := by
      intro h; have p := abs_lt.mp h
      have A := coord a ha; have B := coord b hb; omega
    have zeros (a b : Fin n) (ha : a ∈ P) (hb : b ∈ P) (ea : bit a = false) (eb : bit b = false)
        (h : |H a-H b| < 12) : H a = H b := by
      have p := abs_lt.mp h; have A := coord a ha; have B := coord b hb
      have ta := tag a ha; have tb := tag b hb; simp [ea,eb] at ta tb; omega
    have as := tag s hs; have am := tag m hm; have at' := tag t ht
    have vs : bit s = false := by cases e : bit s <;> simp [e,k] at as ⊢
    have vm : bit m = true := by cases e : bit m <;> simp [e,k,hm6] at am ⊢
    have vt : bit t = false := by
      have diff : H t-H s = 12 := by omega
      cases e : bit t <;> simp [e,k,diff] at at' ⊢
    refine ⟨vs,vm,vt,?_,?_,Finset.univ.filter (fun a => H a = H s),by simp,by simp [show H t ≠ H s by omega],?_⟩
    · intro a ha b hb hd
      have h := (PEqualNP.Outside.L_lib_2703.metricInfo conn H hedge a b).1
      exact equalTag a b ha hb (small a b ha hb (by omega))
    · intro e
      rcases (hw e).2.2 with ⟨z,h⟩ | ⟨w,h⟩
      · exact Or.inl ⟨equalTag _ _ (uv e).1 (uv e).2 h.symm,z⟩
      · refine Or.inr ⟨?_,w⟩
        intro eqb
        have ta := tag _ (uv e).1; have tb := tag _ (uv e).2
        have ca := coord _ (uv e).1; have cb := coord _ (uv e).2
        rw [eqb] at ta
        have dis := (abs_eq (by decide : (0 : Int) ≤ 6)).1 h
        omega
    · intro a ha b hb ea eb linked
      have eqh : H a = H b := by
        apply zeros a b ha hb ea eb
        rcases linked with d | ⟨e,he⟩
        · have := (PEqualNP.Outside.L_lib_2703.metricInfo conn H hedge a b).1; omega
        · have step := (hw e).2.2
          have bound : |H (v e)-H (u e)| < 12 := by
            rcases step with ⟨_,h⟩ | ⟨_,h⟩ <;> simp [h]
          rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · rw [abs_sub_comm]; exact bound
          · exact bound
      simp [eqh]
  · rintro ⟨bs,bm,bt,short,labels,S,sS,tS,cut⟩
    let w := fun a => PEqualNP.Outside.L_lib_2703.level (bit a) (a ∈ S)
    have evenW (a : Fin n) (_ : a ∈ P) : w a % 2 = 0 := by
      cases h : bit a <;> by_cases e : a ∈ S <;> simp [w,PEqualNP.Outside.L_lib_2703.level,h,e]
    have comp (a : Fin n) (ha : a ∈ P) (b : Fin n) (hb : b ∈ P) : w b ≤ w a + (G.dist a b : Int) := by
      apply PEqualNP.Outside.L_lib_2703.levelBound
      · exact short a ha b hb
      · intro hd ea eb; exact cut a ha b hb ea eb (Or.inl hd)
    obtain ⟨H,edge,fixH⟩ := PEqualNP.Outside.L_lib_2703.extend conn side col P ⟨s,hs⟩ sides w evenW comp
    have Hs : H s = 0 := by simp [fixH s hs,w,PEqualNP.Outside.L_lib_2703.level,bs,sS]
    have Hm : H m = 6 := by simp [fixH m hm,w,PEqualNP.Outside.L_lib_2703.level,bm]
    have Ht : H t = 12 := by simp [fixH t ht,w,PEqualNP.Outside.L_lib_2703.level,bt,tS]
    let f := fun a : Fin n => (⟨(H a % 3).toNat, by omega⟩ : Fin 3)
    have fz (a : Fin n) (ha : a ∈ P) : f a = 0 := by
      apply Fin.ext; change (H a % 3).toNat = 0
      cases e : bit a <;> by_cases z : a ∈ S <;> simp [fixH a ha,w,PEqualNP.Outside.L_lib_2703.level,e,z]
    refine ⟨H,f,fun _ => 1,1,1,?_,edge,?_,by omega,by omega,?_,?_,?_,?_,?_⟩
    · intro a; change H a % 3 = ((H a % 3).toNat : Int); omega
    · intro a ha; refine ⟨fz a ha,?_⟩
      cases e : bit a <;> by_cases z : a ∈ S <;> simp [Hs,fixH a ha,w,PEqualNP.Outside.L_lib_2703.level,e,z]
    · simp [fz s hs]
    · simp [fz m hm]
    · simp [fz m hm]
    · simp [fz t ht]
    · intro e
      refine ⟨by simp [fz _ (uv e).1], by simp [fz _ (uv e).2],?_⟩
      rw [fixH _ (uv e).1,fixH _ (uv e).2]
      rcases labels e with ⟨eqb,z⟩ | ⟨neb,z⟩
      · left; refine ⟨z,Eq.symm ?_⟩
        apply PEqualNP.Outside.L_lib_2703.levelSame _ _ eqb
        intro eu ev
        exact cut _ (uv e).1 _ (uv e).2 eu ev (Or.inr ⟨e,Or.inl ⟨rfl,rfl⟩⟩)
      · exact Or.inr ⟨z,PEqualNP.Outside.L_lib_2703.levelDiff _ _ (Ne.symm neb)⟩
