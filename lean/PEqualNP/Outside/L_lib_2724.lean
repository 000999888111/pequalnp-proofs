import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Order.Int.LeastGreatest

namespace PEqualNP.Outside.L_lib_2724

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

lemma liftPins {I : Type} [Fintype I] [Nonempty I] (tip : I → Fin n) (w : I → Int)
    (conn : G.Connected) (side : Fin n → Bool) (col : ∀ a b, G.Adj a b → side a ≠ side b)
    (hs : ∀ i, side (tip i) = false) (ev : ∀ i, w i % 2 = 0)
    (comp : ∀ i j, w j ≤ w i + (G.dist (tip i) (tip j) : Int)) :
    ∃ H : Fin n → Int, (∀ a b, G.Adj a b → |H a-H b| = 1) ∧ ∀ i, H (tip i) = w i := by
  classical
  let H := fun v => Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset I).Nonempty)
    (fun i => w i + (G.dist (tip i) v : Int))
  have att (a : Fin n) : ∃ i : I, H a = w i + (G.dist (tip i) a : Int) := by
    obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty : (Finset.univ : Finset I).Nonempty)
      (fun i => w i + (G.dist (tip i) a : Int))
    exact ⟨i,h⟩
  have se : ∀ a b, G.Adj a b → |((side a).toNat : Int)-(side b).toNat| = 1 := by
    intro a b hab; have ne := col a b hab
    cases e : side a <;> cases f : side b <;> simp_all
  have par (a : Fin n) : (H a - (side a).toNat) % 2 = 0 := by
    obtain ⟨i,h⟩ := att a
    have d := (metricInfo conn (fun v => ((side v).toNat : Int)) se (tip i) a).2
    simp only [hs i, Bool.toNat_false, Nat.cast_zero, zero_sub] at d
    have := ev i; omega
  have lip (a b : Fin n) (ab : G.Adj a b) : H b ≤ H a + 1 := by
    obtain ⟨i,h⟩ := att a
    have tr : G.dist (tip i) b ≤ G.dist (tip i) a + G.dist a b := conn.dist_triangle
    rw [SimpleGraph.dist_eq_one_iff_adj.2 ab] at tr
    have hh : H b ≤ w i + (G.dist (tip i) b : Int) := Finset.inf'_le _ (Finset.mem_univ i)
    omega
  refine ⟨H,?_,?_⟩
  · intro a b ab
    have l := lip a b ab; have r := lip b a ab.symm
    have pa := par a; have pb := par b; have ne := col a b ab
    apply (abs_eq (by decide : (0 : Int) ≤ 1)).2
    cases e : side a <;> cases f : side b <;> simp [e,f] at ne pa pb <;> omega
  · intro j; apply le_antisymm
    · have h : H (tip j) ≤ w j + (G.dist (tip j) (tip j) : Int) := Finset.inf'_le _ (Finset.mem_univ j)
      simpa using h
    · apply Finset.le_inf'; intro i _; exact comp i j

lemma envelope {I : Type} [DecidableEq I] (ok : I → I → Int → Prop) (good : (I → Int) → Prop)
    (he : ∃ z, good z) (spec : ∀ z, good z ↔ ∀ i j, ok i j (z j-z i))
    (bounded : ∀ i j, ∃ B, ∀ d, ok i j d → d ≤ B)
    (down : ∀ i j d e, ok i j d → e ≤ d → ok i j e) :
    ∃ cap D : I → I → Int,
      (∀ i j d, ok i j d ↔ d ≤ cap i j) ∧
      (∀ i, D i i = 0) ∧ (∀ i j, D i j ≤ cap i j) ∧
      (∀ i j k, D i k ≤ D i j + D j k) ∧
      (∀ E : I → I → Int, (∀ i, E i i = 0) → (∀ i j, E i j ≤ cap i j) →
        (∀ i j k, E i k ≤ E i j + E j k) → ∀ i j, E i j ≤ D i j) ∧
      (∀ i, good (D i)) ∧ ∀ (T : Finset I) (x : I → Int),
        (∃ z, good z ∧ ∀ i ∈ T, z i = x i) ↔ ∀ i ∈ T, ∀ j ∈ T, x j-x i ≤ D i j := by
  classical
  obtain ⟨z₀,h₀⟩ := he
  have hc (i j : I) := Int.exists_greatest_of_bdd (bounded i j) ⟨_,(spec z₀).1 h₀ i j⟩
  choose cap hcap hmax using hc
  have loc (i j : I) (d : Int) : ok i j d ↔ d ≤ cap i j :=
    ⟨hmax i j d,down i j _ _ (hcap i j)⟩
  let W := fun (i j : I) (d : Int) => ∃ z, good z ∧ d = z j-z i
  have mx (i j : I) : ∃ d, W i j d ∧ ∀ e, W i j e → e ≤ d := by
    apply Int.exists_greatest_of_bdd
    · refine ⟨cap i j,?_⟩; rintro _ ⟨z,h,rfl⟩; exact hmax i j _ ((spec z).1 h i j)
    · exact ⟨_,z₀,h₀,rfl⟩
  choose D witness greatest using mx
  have bound (z : I → Int) (hz : good z) (i j : I) : z j-z i ≤ D i j :=
    greatest i j _ ⟨z,hz,rfl⟩
  have diag (i : I) : D i i = 0 := by
    obtain ⟨z,_,e⟩ := witness i i; rw [e,sub_self]
  have dc (i j : I) : D i j ≤ cap i j := by
    obtain ⟨z,h,e⟩ := witness i j; rw [e]; exact hmax i j _ ((spec z).1 h i j)
  have tri (i j k : I) : D i k ≤ D i j+D j k := by
    obtain ⟨z,h,e⟩ := witness i k
    have l := bound z h i j; have r := bound z h j k; omega
  have row (E : I → I → Int) (leC : ∀ i j, E i j ≤ cap i j)
      (tr : ∀ i j k, E i k ≤ E i j+E j k) (i : I) : good (E i) := by
    apply (spec _).2; intro a b; apply (loc ..).2
    have := tr i a b; have := leC a b; omega
  refine ⟨cap,D,loc,diag,dc,tri,?_,row D dc tri,?_⟩
  · intro E ed ec et i j
    simpa [ed i] using bound (E i) (row E ec et i) i j
  · intro T x; constructor
    · rintro ⟨z,h,hfix⟩ i hi j hj; simpa [hfix i hi,hfix j hj] using bound z h i j
    · intro consistent
      by_cases nonem : T.Nonempty
      · let z := fun j => T.inf' nonem (fun i => x i+D i j)
        refine ⟨z,(spec z).2 ?_,?_⟩
        · intro i j
          obtain ⟨a,ha,eqn⟩ := Finset.exists_mem_eq_inf' nonem (fun a => x a+D a i)
          have ei : z i = x a+D a i := eqn
          have ej : z j ≤ x a+D a j := Finset.inf'_le _ ha
          have tr := tri a i j; have up := dc i j
          apply (loc ..).2; omega
        · intro i hi; apply le_antisymm
          · have h : z i ≤ x i+D i i := Finset.inf'_le _ hi; simpa [diag i] using h
          · apply Finset.le_inf'; intro a ha; have := consistent a ha i hi; omega
      · exact ⟨z₀,h₀,fun i hi => (nonem ⟨i,hi⟩).elim⟩

end PEqualNP.Outside.L_lib_2724

theorem PEqualNP.Outside.L_lib_2724 : (∀ n p q : Nat, let P := Fin (p+1)
  ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : P → Fin n)
      (u v : Fin q → P) (A : Fin q → Finset Int) (bit : P → Bool),
    G.Connected → (∀ a b, G.Adj a b → side a ≠ side b) →
    (∀ i, side (tip i) = false) →
    let b := fun i : P => if bit i then (1 : Int) else 0
    let matchBit := fun (e : Fin q) (x : Int) => x % 2 = (b (v e) - b (u e)) % 2
    (∀ e x y z, x ∈ A e → z ∈ A e → matchBit e x → matchBit e y → matchBit e z →
      x ≤ y → y ≤ z → y ∈ A e) →
    let good := fun (z : P → Int) =>
      ∃ (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
        (∀ a, H a % 3 = ((f a).val : Int)) ∧
        (∀ a a', G.Adj a a' → |H a - H a'| = 1) ∧
        (∀ i, H (tip i) = 6*(2*z i+b i)) ∧
        ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧
          2*(z (v e)-z (u e))+b (v e)-b (u e) ∈ A e
    (∃ z, good z) →
    let localOK := fun (i j : P) (d : Int) =>
      let x := 2*d+b j-b i
      6*x ≤ (G.dist (tip i) (tip j) : Int) ∧
      (∀ e, u e = i → v e = j → ∃ a ∈ A e, matchBit e a ∧ x ≤ a) ∧
      (∀ e, u e = j → v e = i → ∃ a ∈ A e, matchBit e a ∧ x ≤ -a)
    ∃ cap D : P → P → Int,
      (∀ i j d, localOK i j d ↔ d ≤ cap i j) ∧
      (∀ i, D i i = 0) ∧ (∀ i j, D i j ≤ cap i j) ∧
      (∀ i j k, D i k ≤ D i j + D j k) ∧
      (∀ E : P → P → Int, (∀ i, E i i = 0) → (∀ i j, E i j ≤ cap i j) →
        (∀ i j k, E i k ≤ E i j + E j k) → ∀ i j, E i j ≤ D i j) ∧
      (∀ i, good (D i)) ∧
      ∀ (T : Finset P) (x : P → Int),
        (∃ z, good z ∧ ∀ i ∈ T, z i = x i) ↔ ∀ i ∈ T, ∀ j ∈ T, x j - x i ≤ D i j) := by
  classical
  intro n p q P G side tip u v A bit conn col pins b mb interval good feasible ok
  apply PEqualNP.Outside.L_lib_2724.envelope ok good feasible
  · intro z
    let delta := fun e => 2*(z (v e)-z (u e))+b (v e)-b (u e)
    have parity (e : Fin q) : mb e (delta e) := by dsimp [mb,delta]; omega
    constructor
    · rintro ⟨H,f,mid,_,edges,fixH,hw⟩ i j
      have hd := abs_le.mp ((PEqualNP.Outside.L_lib_2724.metricInfo conn H edges (tip i) (tip j)).1)
      rw [fixH i,fixH j] at hd
      refine ⟨by omega,?_,?_⟩
      · rintro e rfl rfl
        exact ⟨delta e,(hw e).2.2,parity e,le_rfl⟩
      · rintro e rfl rfl
        exact ⟨delta e,(hw e).2.2,parity e,by dsimp [delta]; omega⟩
    · intro tests
      let w := fun i : P => 6*(2*z i+b i)
      have comp (i j : P) : w j ≤ w i + (G.dist (tip i) (tip j) : Int) := by
        have h := (tests i j).1; dsimp [w]; omega
      obtain ⟨H,edge,fixH⟩ := PEqualNP.Outside.L_lib_2724.liftPins tip w conn side col pins (by intro i; dsimp [w]; omega) comp
      let f := fun a : Fin n => (⟨(H a % 3).toNat, by omega⟩ : Fin 3)
      have fz (i : P) : f (tip i) = 0 := by
        apply Fin.ext; change (H (tip i) % 3).toNat = 0; rw [fixH i]; dsimp [w]; omega
      refine ⟨H,f,fun _ => 1,?_,edge,fixH,?_⟩
      · intro a; change H a % 3 = ((H a % 3).toNat : Int); omega
      · intro e; refine ⟨by simp [fz],by simp [fz],?_⟩
        obtain ⟨upper,hu,pu,bu⟩ := (tests (u e) (v e)).2.1 e rfl rfl
        obtain ⟨lower,hl,pl,bl⟩ := (tests (v e) (u e)).2.2 e rfl rfl
        apply interval e lower (delta e) upper hl hu pl (parity e) pu _ bu
        dsimp only [delta]; omega
  · intro i j
    refine ⟨max 0 ((G.dist (tip i) (tip j) : Int)-6*(b j-b i)),?_⟩
    rintro d ⟨bd,_,_⟩; omega
  · rintro i j d e ⟨bound,forward,backward⟩ le
    refine ⟨by omega,?_,?_⟩
    · intro a ha hb
      obtain ⟨x,hx,par,up⟩ := forward a ha hb
      exact ⟨x,hx,par,by omega⟩
    · intro a ha hb
      obtain ⟨x,hx,par,up⟩ := backward a ha hb
      exact ⟨x,hx,par,by omega⟩
