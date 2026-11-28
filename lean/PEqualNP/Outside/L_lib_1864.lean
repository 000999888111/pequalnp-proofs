import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1864_aux

def failureCost (u a b : Nat) := (a - (u-2)) + (b - (u-2))

theorem separateLoss {u a b f : Nat} :
    (∀ i j : Nat, i ≤ a → j ≤ b → i+j ≤ f → u-1 ≤ a-i ∨ u-1 ≤ b-j) ↔
    (u ≤ 1 ∨ f < failureCost u a b) := by
  unfold failureCost
  constructor
  · intro h
    by_cases t : u ≤ 1
    · exact Or.inl t
    · right
      by_contra! bad
      have z := h (a-(u-2)) (b-(u-2)) (by omega) (by omega) bad
      omega
  · rintro hh i j ia jb ij
    omega

theorem concentrate {u a b : Nat} (ha : a ≤ u) (hb : b ≤ u) :
    failureCost u a b ≤ failureCost u (min u (a+b)) (a+b-u) := by
  unfold failureCost
  omega

theorem optimumParity {u total f : Nat} (hu : 2 ≤ u) (ht : total ≤ 2*u) :
    (∃ a b : Nat, a ≤ u ∧ b ≤ u ∧ a+b = total ∧ f < failureCost u a b) ↔
    f ≤ 3 ∧ f+1+(u-2)*((f+2)/2) ≤ total := by
  have cap : ∀ a b, a ≤ u → b ≤ u → failureCost u a b ≤ 4 := by
    intro a b ha hb
    unfold failureCost
    omega
  have filled (hf : f ≤ 3) :
      f < failureCost u (min u total) (total-u) ↔ f+1+(u-2)*((f+2)/2) ≤ total := by
    unfold failureCost
    interval_cases f <;> simp <;> omega
  constructor
  · rintro ⟨a,b,ha,hb,rfl,good⟩
    have bound := cap a b ha hb
    have hf : f ≤ 3 := by omega
    exact ⟨hf,(filled hf).mp (good.trans_le (concentrate ha hb))⟩
  · rintro ⟨hf,good⟩
    exact ⟨min u total,total-u,by omega,by omega,by omega,(filled hf).mpr good⟩

end PEqualNP.Outside.L_lib_1864_aux

namespace PEqualNP.Outside.L_lib_1864_aux
abbrev Col (n : Nat) := Finset (Fin n)
def independent (A : Col n) := ∀ x ∈ A, finRotate n x ∉ A
def pool (q : Nat) (G : Col n) := ∃ A : Col n, independent A ∧ A.card=q+1 ∧ q≤(A ∩ G).card
def side (n p : Nat) := Finset.univ.filter (fun x : Fin n => x.val % 2=p)

theorem rotateVal (x : Fin n) : (finRotate n x).val=(x.val+1)%n := by
  have := x.neZero
  rw [finRotate_apply,Fin.val_add]
  simp [Nat.add_mod_mod]

theorem sideCard (u p : Nat) (hp : p<2) : (side (2*u) p).card=u := by
  let f : Fin u ↪ Fin (2*u) := ⟨fun i=>⟨2*i.val+p,by omega⟩, by
    intro a b eq
    have h := congrArg Fin.val eq
    apply Fin.ext
    change 2*a.val+p=2*b.val+p at h
    omega⟩
  have eq : side (2*u) p=Finset.univ.map f := by
    ext x
    simp only [side,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    constructor
    · intro h
      exact ⟨⟨x.val/2,by omega⟩,Fin.ext (by change 2*(x.val/2)+p=x.val;omega)⟩
    · rintro ⟨i,rfl⟩
      change (2*i.val+p)%2=p
      omega
  simp [eq]

theorem sideInd (u p : Nat) : independent (side (2*u) p) := by
  intro x hx hh
  have h := (Finset.mem_filter.mp hx).2
  have k := (Finset.mem_filter.mp hh).2
  change (finRotate (2*u) x).val % 2=p at k
  rw [rotateVal] at k
  by_cases bound : x.val+1<2*u
  · rw [Nat.mod_eq_of_lt bound] at k;omega
  · have eq : x.val+1=2*u := by omega
    rw [eq,Nat.mod_self] at k;omega

theorem maxInd {u : Nat} (hu : 0<u) {A : Col (2*u)} (ok : independent A) (card : A.card=u) :
    ∃ p<2, A=side (2*u) p := by
  classical
  let rot := finRotate (2*u)
  have sub : A.map rot.toEmbedding ⊆ Aᶜ := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_compl.mpr (ok y hy)
  have eq : A.map rot.toEmbedding = Aᶜ := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [Finset.card_map,Finset.card_compl,Fintype.card_fin,card];omega
  have alt (x : Fin (2*u)) : rot x ∈ A ↔ x ∉ A := by
    have hm : rot x ∈ Aᶜ ↔ x ∈ A := by rw [←eq];exact Finset.mem_map' ..
    simp only [Finset.mem_compl] at hm
    tauto
  let p := if (⟨0,by omega⟩ : Fin (2*u))∈A then 0 else 1
  have hp : p<2 := by dsimp [p];split <;> omega
  have spec (i : Nat) (hi : i<2*u) : (⟨i,hi⟩ : Fin (2*u)) ∈ A ↔ i % 2=p := by
    induction i with
    | zero => simp [p]
    | succ i ih =>
      have prev : i<2*u := by omega
      let y : Fin (2*u) := ⟨i,prev⟩
      have nxt : rot y=⟨i+1,hi⟩ := Fin.ext (by rw [show (rot y).val=(i+1)%(2*u) from rotateVal y,Nat.mod_eq_of_lt hi])
      rw [←nxt,alt]
      change (¬ (⟨i,prev⟩ : Fin (2*u))∈A) ↔ _
      rw [ih prev];omega
  refine ⟨p,hp,?_⟩
  ext x
  simpa only [side,Finset.mem_filter,Finset.mem_univ,true_and] using spec x.val x.isLt

theorem poolEven {u : Nat} (hu : 0<u) (G : Col (2*u)) :
    pool (u-1) G ↔ ∃ p<2, u-1≤(side (2*u) p ∩ G).card := by
  constructor
  · rintro ⟨A,ok,card,good⟩
    obtain ⟨p,hp,rfl⟩:=maxInd hu ok (by omega)
    exact ⟨p,hp,good⟩
  · rintro ⟨p,hp,ok⟩
    exact ⟨_,sideInd u p,(sideCard u p hp).trans (by omega),ok⟩

end PEqualNP.Outside.L_lib_1864_aux

namespace PEqualNP.Outside.L_lib_1864_aux
theorem adversary {α : Type} [DecidableEq α] (X Y : Finset α) (disj : Disjoint X Y)
    (u f : Nat) (hu : 2≤u) :
    (∀ D ⊆ X∪Y, D.card≤f → u-1≤(X\D).card ∨ u-1≤(Y\D).card) ↔
      f < failureCost u X.card Y.card := by
  classical
  have equal (D : Finset α) (Z : Finset α) : (Z\D).card=Z.card-(Z∩D).card := by
    have eq : Z\D=Z\(Z∩D) := by ext;simp only [Finset.mem_sdiff,Finset.mem_inter];tauto
    rw [eq,Finset.card_sdiff_of_subset Finset.inter_subset_left]
  constructor
  · intro h
    have bad := (separateLoss (u:=u) (a:=X.card) (b:=Y.card) (f:=f)).mp
    apply (or_iff_right (by omega : ¬ u≤1)).mp
    apply bad
    intro i j hi hj cost
    obtain ⟨A,hA,nA⟩:=Finset.exists_subset_card_eq hi
    obtain ⟨B,hB,nB⟩:=Finset.exists_subset_card_eq hj
    have ab := disj.mono hA hB
    have xa : X∩(A∪B)=A := by
      ext x;simp only [Finset.mem_inter,Finset.mem_union];constructor
      · rintro ⟨hx,ha|hb⟩
        · exact ha
        · exact (Finset.disjoint_left.mp disj hx (hB hb)).elim
      · intro h;exact ⟨hA h,Or.inl h⟩
    have yb : Y∩(A∪B)=B := by
      ext x;simp only [Finset.mem_inter,Finset.mem_union];constructor
      · rintro ⟨hy,ha|hb⟩
        · exact (Finset.disjoint_left.mp disj (hA ha) hy).elim
        · exact hb
      · intro h;exact ⟨hB h,Or.inr h⟩
    have z:=h (A∪B) (Finset.union_subset_union hA hB) (by simpa [Finset.card_union_of_disjoint ab,nA,nB] using cost)
    rwa [equal _ X,equal _ Y,xa,yb,nA,nB] at z
  · intro hf D sub small
    have sp : Disjoint (X∩D) (Y∩D) := disj.mono Finset.inter_subset_left Finset.inter_subset_left
    have join : (X∩D)∪(Y∩D)⊆D := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have bound:=Finset.card_le_card join
    rw [Finset.card_union_of_disjoint sp] at bound
    rw [equal _ X,equal _ Y]
    exact separateLoss.mpr (Or.inr hf) _ _ (Finset.card_le_card Finset.inter_subset_left)
      (Finset.card_le_card Finset.inter_subset_left) (by omega)

theorem sideSplit (u : Nat) (S : Col (2*u)) :
    Disjoint (side (2*u) 0 ∩ S) (side (2*u) 1 ∩ S) ∧
    (side (2*u) 0 ∩ S) ∪ (side (2*u) 1 ∩ S)=S := by
  constructor
  · rw [Finset.disjoint_left];intro x hx hy
    simp only [side,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and] at hx hy
    omega
  · ext x;simp only [side,Finset.mem_inter,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
    have : x.val % 2=0 ∨ x.val % 2=1 := by omega
    tauto

theorem robustEven {u f : Nat} (hu : 2 ≤ u) (S : Col (2*u)) :
    (∀ D⊆S, D.card≤f → pool (u-1) (S\D)) ↔ f < failureCost u
      (side (2*u) 0 ∩ S).card (side (2*u) 1 ∩ S).card := by
  have split:=sideSplit u S
  rw [←adversary _ _ split.1 u f hu,split.2]
  apply forall_congr';intro D
  apply forall_congr';intro _
  apply forall_congr';intro _
  rw [poolEven (by omega)]
  have inter (p) : side (2*u) p ∩ (S\D) = (side (2*u) p ∩ S) \ D := by ext;simp;tauto
  simp only [inter]
  constructor
  · rintro ⟨p,hp,good⟩;interval_cases p <;> tauto
  · rintro (a|b)
    · exact ⟨0,by decide,a⟩
    · exact ⟨1,by decide,b⟩
end PEqualNP.Outside.L_lib_1864_aux

namespace PEqualNP.Outside.L_lib_1864_aux

theorem embedsNeighbors (e : Fin m ↪o Fin n) (x y : Fin m) (h : finRotate n (e x) = e y) :
    finRotate m x = y := by
  have val := congrArg Fin.val h
  rw [rotateVal] at val
  apply Fin.ext
  rw [rotateVal]
  by_cases bound : (e x).val+1<n
  · rw [Nat.mod_eq_of_lt bound] at val
    have xy : x<y := e.lt_iff_lt.mp (show (e x).val < (e y).val by omega)
    let z : Fin m := ⟨x.val+1,by omega⟩
    have xz : (e x).val < (e z).val := e.strictMono (show x<z by exact Nat.lt_succ_self _)
    have zy : (e z).val ≤ (e y).val := e.monotone (show z≤y by change x.val+1≤y.val;omega)
    have ez : e z=e y := Fin.ext (by omega)
    have zz := congrArg Fin.val (e.injective ez)
    rw [Nat.mod_eq_of_lt (show x.val+1 < m by omega)]
    exact zz
  · have last : (e x).val+1=n := by omega
    rw [last,Nat.mod_self] at val
    have lb : x.val+1=m := by
      by_contra ne
      let z : Fin m := ⟨x.val+1,by omega⟩
      have large : (e x).val < (e z).val := e.strictMono (Nat.lt_succ_self x.val : x<z)
      have := (e z).isLt
      omega
    have fst : y.val=0 := by
      by_contra ne
      let z : Fin m := ⟨0,by omega⟩
      have tooSmall : (e z).val < (e y).val := e.strictMono (show z<y by change 0<y.val;omega)
      omega
    rw [lb,Nat.mod_self,fst]

theorem mapInd (e : Fin m ↪o Fin n) {A : Col m} (free : independent A) :
    independent (A.map e.toEmbedding) := by
  intro x hx hy
  obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hx
  obtain ⟨b,hb,eq⟩:=Finset.mem_map.mp hy
  exact free a ha ((embedsNeighbors e a b eq.symm).symm ▸ hb)

theorem abundant {q n : Nat} (G : Col n) (room : 2*(q+1)≤n) (many : 2*q-1≤G.card) :
    pool q G := by
  classical
  obtain ⟨T,hT,num⟩:=Finset.exists_subset_card_eq many
  obtain ⟨E,hE,_,size⟩:=Finset.exists_subsuperset_card_eq (Finset.subset_univ T)
    (show T.card≤2*(q+1) by omega) (by simpa using room)
  let e:=E.orderEmbOfFin size
  let A (p) := (side (2*(q+1)) p).map e.toEmbedding
  have either (x : Fin n) (hx : x∈T) : x∈A 0 ∨ x∈A 1 := by
    have inRange : x∈Set.range e := by simpa [e] using hE hx
    obtain ⟨y,rfl⟩:=inRange
    have sideAll : y∈side (2*(q+1)) 0 ∨ y∈side (2*(q+1)) 1 := by simp [side];omega
    rcases sideAll with h|h
    · exact Or.inl (Finset.mem_map_of_mem _ h)
    · exact Or.inr (Finset.mem_map_of_mem _ h)
  have sub : T⊆(A 0 ∩ G) ∪ (A 1 ∩ G) := by
    intro x hx
    rcases either x hx with ha|ha
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha,hT hx⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨ha,hT hx⟩)
  have sz:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have pick : ∃ p<2, q≤(A p ∩ G).card := by
    by_cases h : q≤(A 0 ∩ G).card
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,by omega⟩
  obtain ⟨p,hp,meet⟩:=pick
  exact ⟨A p,mapInd e (sideInd _ _),by simp [A,sideCard _ _ hp],meet⟩
end PEqualNP.Outside.L_lib_1864_aux

namespace PEqualNP.Outside.L_lib_1864_aux
def initialSegment (n t : Nat) : Col n := Finset.univ.filter (fun x : Fin n => x.val<t)
@[simp] theorem inPrefix (x : Fin n) : x∈initialSegment n t ↔ x.val<t := by simp [initialSegment]

theorem initialSegmentCard (h : t≤n) : (initialSegment n t).card=t := by
  have eq : initialSegment n t=Finset.univ.map (Fin.castLEEmb h) := by
    ext x
    simp only [inPrefix,Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · intro z;exact ⟨⟨x.val,z⟩,Fin.ext rfl⟩
    · rintro ⟨y,rfl⟩;exact y.isLt
  simp [eq]

theorem packPrefix {A : Col n} (free : independent A) (t : Nat) :
    (A ∩ initialSegment n t).card≤(t+1)/2 := by
  rw [←Finset.card_range ((t+1)/2)]
  apply Finset.card_le_card_of_injOn (fun x : Fin n => x.val/2)
  · intro x hx
    have lt:= (inPrefix x).mp (Finset.mem_inter.mp hx).2
    exact Finset.mem_range.mpr (show x.val/2<(t+1)/2 by omega)
  · intro x hx y hy h
    have fx: x∈A := (Finset.mem_inter.mp hx).1
    have fy: y∈A := (Finset.mem_inter.mp hy).1
    have gap (a b : Fin n) (ha : a∈A) (hb : b∈A) : a.val+1≠b.val := by
      intro eq
      have adj : finRotate n a=b := Fin.ext (by rw [rotateVal,eq,Nat.mod_eq_of_lt b.isLt])
      exact free a ha (adj ▸ hb)
    have :=gap x y fx fy
    have :=gap y x fy fx
    change x.val/2=y.val/2 at h
    apply Fin.ext;omega

def resilient (q f : Nat) (S : Col n) := ∀ D⊆S, D.card≤f → pool q (S\D)

theorem uniform {n q a f : Nat} (ha : a≤n) (room : 2*(q+1)≤n) :
    (∀ S : Col n, S.card=a → resilient q f S) ↔ q=0 ∨ 2*q-1+f≤a := by
  constructor
  · intro all
    by_cases hq : q=0
    · exact Or.inl hq
    · right
      let S:=initialSegment n a
      let T:=initialSegment n (a-f)
      have cntS : S.card=a := initialSegmentCard ha
      have cntT : T.card=a-f := initialSegmentCard (by omega)
      have incl : T⊆S := by intro x hx;exact (inPrefix x).mpr ((inPrefix x).mp hx |>.trans_le (Nat.sub_le _ _))
      have ok:= all S cntS (S\T) Finset.sdiff_subset (by rw [Finset.card_sdiff_of_subset incl,cntS,cntT];omega)
      have diff : S\(S\T)=T := by ext x;simp only [Finset.mem_sdiff];tauto
      rw [diff] at ok
      obtain ⟨A,free,_,meet⟩:=ok
      have b:=packPrefix free (a-f)
      change q≤(A∩initialSegment n (a-f)).card at meet
      omega
  · intro bound S cnt D sub small
    apply abundant _ room
    rw [Finset.card_sdiff_of_subset sub,cnt]
    rcases bound with rfl|h <;> omega

theorem existsEven {u a f : Nat} (hu : 2≤u) (ha : a≤2*u) :
    (∃ S : Col (2*u), S.card=a ∧ resilient (u-1) f S) ↔
    f≤3 ∧ f+1+(u-2)*((f+2)/2)≤a := by
  rw [←optimumParity hu ha]
  constructor
  · rintro ⟨S,cnt,ok⟩
    have part:=sideSplit u S
    refine ⟨_,_,(Finset.card_le_card Finset.inter_subset_left).trans_eq (sideCard u 0 (by decide)),
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (sideCard u 1 (by decide)),?_,(robustEven hu S).mp ok⟩
    rw [←Finset.card_union_of_disjoint part.1,part.2,cnt]
  · rintro ⟨i,j,hi,hj,total,cost⟩
    obtain ⟨X,hX,cX⟩:=Finset.exists_subset_card_eq (hi.trans_eq (sideCard u 0 (by decide)).symm)
    obtain ⟨Y,hY,cY⟩:=Finset.exists_subset_card_eq (hj.trans_eq (sideCard u 1 (by decide)).symm)
    have disj : Disjoint (side (2*u) 0) (side (2*u) 1) := by
      rw [Finset.disjoint_left];intro x hx hy
      simp [side] at hx hy;omega
    refine ⟨X∪Y,by rw [Finset.card_union_of_disjoint (disj.mono hX hY),cX,cY,total],(robustEven hu _).mpr ?_⟩
    have xeq : (side (2*u) 0 ∩ (X∪Y))=X := by
      ext x;simp only [Finset.mem_inter,Finset.mem_union]
      have := @hX x;have := @hY x;have sep : x∈side (2*u) 0 → x∈side (2*u) 1 → False := fun a b=>Finset.disjoint_left.mp disj a b
      tauto
    have yeq : (side (2*u) 1 ∩ (X∪Y))=Y := by
      ext x;simp only [Finset.mem_inter,Finset.mem_union]
      have := @hX x;have := @hY x;have sep : x∈side (2*u) 0 → x∈side (2*u) 1 → False := fun a b=>Finset.disjoint_left.mp disj a b
      tauto
    rwa [xeq,yeq,cX,cY]
end PEqualNP.Outside.L_lib_1864_aux

namespace PEqualNP.Outside.L_lib_1864_aux

def move (A : Col n) := A.map (finRotate n).toEmbedding
def diff (X Y : Finset α) [DecidableEq α] := (X\Y)∪(Y\X)
def pattern {J : Type} [Fintype J] (P : J → Col n) (x : Fin n) := Finset.univ.filter (fun j => x ∈ P j)
def load {J : Type} [Fintype J] (P : J → Col n) (x : Fin n) := (pattern P x).card
def score {J : Type} [Fintype J] (P : J → Col n) (U : Col n) :=
  (Finset.univ.filter (fun j=> (U ∩ P j).card % 2 ≠ (move U ∩ P j).card % 2)).card

theorem memMove (A : Col n) (x : Fin n) :
    x ∈ move A  ↔  (finRotate n).symm x  ∈  A := by
  change x ∈ A.map _  ↔  _
  rw [←Finset.mem_map_equiv]
theorem memMoveRot (A : Col n) (x : Fin n) : finRotate n x ∈ move A  ↔  x ∈ A := by rw [memMove,Equiv.symm_apply_apply]
theorem moveSpec (A : Col n) : move A=Finset.univ.filter (fun x : Fin n =>
    ∃ y ∈ A, x.val=(y.val+1)%n) := by
  ext x
  simp only [move,Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨y,hy,rfl⟩;exact ⟨y,hy,rotateVal y⟩
  · rintro ⟨y,hy,h⟩;exact ⟨y,hy,Fin.ext ((rotateVal y).trans h.symm)⟩

theorem dpar (X Y P : Col n) :
    ((diff X Y ∩ P).card)%2=((X ∩ P).card+(Y ∩ P).card)%2 := by
  let A:=X ∩ P;let B:=Y ∩ P
  have eq : diff X Y ∩ P=(A \ B)∪(B \ A) := by ext;simp [diff,A,B];tauto
  have dis : Disjoint (A \ B) (B \ A) := by rw [Finset.disjoint_left];simp;tauto
  have l:=Finset.card_sdiff_add_card_inter A B;have r:=Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at r;rw [eq,Finset.card_union_of_disjoint dis]
  change _=(A.card+B.card)%2;omega

theorem pairTest {x y : Fin n} (ne : x ≠ y) (U P : Col n) (ends : diff U (move U)={x,y}) :
    ((U ∩ P).card % 2 ≠ (move U ∩ P).card % 2)  ↔  ¬(x ∈ P  ↔  y ∈ P) := by
  have h:=dpar U (move U) P;rw [ends] at h
  by_cases a:x ∈ P <;> by_cases b:y ∈ P <;> simp [Finset.insert_inter_of_mem,Finset.insert_inter_of_notMem,
    Finset.singleton_inter_of_mem,Finset.singleton_inter_of_notMem,a,b,ne] at h ⊢ <;> omega

theorem cutPair {x y : Fin n} (lt : x<y) :
    ∃ U : Col n, U.Nonempty ∧ U ≠ Finset.univ ∧ diff U (move U)={x,y} := by
  let U:=Finset.Ico x y
  have eq : move U=Finset.Ioc x y := by
    ext t
    simp only [move,U,Finset.mem_map,Finset.mem_Ico,Finset.mem_Ioc]
    constructor
    · rintro ⟨i,⟨lo,hi⟩,rfl⟩
      have val : (finRotate n i).val=i.val+1 := (rotateVal i).trans (Nat.mod_eq_of_lt (by omega))
      change x.val < (finRotate n i).val ∧ (finRotate n i).val ≤ y.val
      omega
    · rintro ⟨lo,hi⟩
      let i : Fin n := ⟨t.val-1,by omega⟩
      refine ⟨i,⟨show x.val ≤ t.val-1 by omega,show t.val-1<y.val by omega⟩,Fin.ext ?_⟩
      rw [show ((finRotate n).toEmbedding i).val=(i.val+1)%n from rotateVal i]
      have h : i.val+1=t.val := by dsimp [i];omega
      rw [h,Nat.mod_eq_of_lt t.isLt]
  refine ⟨U,⟨x,Finset.mem_Ico.mpr ⟨le_rfl,lt⟩⟩,?_,?_⟩
  · intro full;have h : y ∈ U := full ▸ Finset.mem_univ _
    exact lt_irrefl y (Finset.mem_Ico.mp h).2
  · rw [eq]
    ext z
    simp only [diff,U,Finset.mem_union,Finset.mem_sdiff,Finset.mem_Ico,Finset.mem_Ioc,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (⟨h1,h2⟩|⟨h1,h2⟩)
      · left;exact le_antisymm (by by_contra! h;exact h2 ⟨h,h1.2.le⟩) h1.1
      · right;exact le_antisymm h1.2 (by by_contra! h;exact h2 ⟨h1.1.le,h⟩)
    · rintro (rfl|rfl) <;> simp [lt,ne_of_lt lt]

theorem pairSeparation {J : Type} [Fintype J] [DecidableEq J] (P : J → Col n) (r : Nat)
    (works : ∀ U : Col n, U.Nonempty  →  U ≠ Finset.univ  →  r ≤ score P U)
    (x y : Fin n) (ne : x ≠ y) : r ≤ (diff (pattern P x) (pattern P y)).card := by
  suffices step : ∀ a b : Fin n, a<b  →  r ≤ (diff (pattern P a) (pattern P b)).card by
    rcases lt_or_gt_of_ne ne with l|l
    · exact step x y l
    · simpa [diff,Finset.union_comm] using step y x l
  intro a b lt
  obtain ⟨U,non,prop,ends⟩:=cutPair lt
  have eq : Finset.univ.filter (fun j=> (U ∩ P j).card % 2 ≠ (move U ∩ P j).card % 2)=diff (pattern P a) (pattern P b) := by
    ext j
    simp only [diff,pattern,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_sdiff,pairTest lt.ne U _ ends]
    tauto
  exact (works U non prop).trans_eq (congrArg Finset.card eq)
end PEqualNP.Outside.L_lib_1864_aux

namespace PEqualNP.Outside.L_lib_1864_aux
open scoped BigOperators

theorem diffCount {α : Type*} [DecidableEq α] (A B : Finset α) :
    (diff A B).card + 2*(A∩B).card=A.card+B.card := by
  have dis : Disjoint (A\B) (B\A) := by rw [Finset.disjoint_left];simp;tauto
  have l:=Finset.card_sdiff_add_card_inter A B
  have r:=Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A] at r
  rw [diff,Finset.card_union_of_disjoint dis];omega

theorem rotateDiff (A : Col n) : (diff A (move A)).card=2*(A\move A).card := by
  have a:=diffCount A (move A)
  have b:=Finset.card_sdiff_add_card_inter A (move A)
  have c : (move A).card=A.card := Finset.card_map _
  omega

theorem cardByIndicators {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α) :
    A.card = ∑ x : α, if x∈A then 1 else 0 := by simp

theorem sumJumps {P : Fin h → Col n} :
    (∑ x : Fin n, (diff (pattern P x) (pattern P ((finRotate n).symm x))).card) =
      ∑ j, 2*((P j)\move (P j)).card := by
  simp_rw [←rotateDiff,cardByIndicators]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  simp [diff,pattern,memMove]

theorem rotateNe (hn : 2≤n) (x : Fin n) : (finRotate n).symm x≠x := by
  intro eq
  have rot : finRotate n x=x := (congrArg (finRotate n) eq).symm.trans ((finRotate n).apply_symm_apply x)
  have t := (rotateVal x).symm.trans (congrArg Fin.val rot)
  by_cases last : x.val+1<n
  · rw [Nat.mod_eq_of_lt last] at t;omega
  · have e : x.val+1=n := by omega
    rw [e,Nat.mod_self] at t;omega

theorem firstOfRuns (B : Col n) : independent (B\move B) := by
  intro x hx hy
  exact (Finset.mem_sdiff.mp hy).2 ((memMoveRot B x).mpr (Finset.mem_sdiff.mp hx).1)

theorem necessary {n k h : Nat} (hn : 2≤n) (G : Col n) (P : Fin h → Col n)
    (arcs : ∀ j, ((P j)\move (P j)).card ≤ 1)
    (cap : ∀ x, load P x ≤ k+1+(if x∈G then 1 else 0))
    (works : ∀ U : Col n, U.Nonempty → U≠Finset.univ → 2*k+1 ≤ score P U) :
    (2*k+1)*n ≤ 2*h ∧ pool ((k+1)*n-1-h) G := by
  let B := Finset.univ.filter (fun x : Fin n => load P x % 2=k % 2)
  let T := diff B (move B)
  let d := fun x : Fin n => (diff (pattern P x) (pattern P ((finRotate n).symm x))).card
  have budget : (∑ x, d x) ≤ 2*h := by
    change (∑ x, (diff ..).card) ≤ _
    rw [sumJumps]
    calc
      _ ≤ ∑ _j : Fin h, 2 := Finset.sum_le_sum (fun j _ => by have := arcs j;omega)
      _ = 2*h := by simp [Nat.mul_comm]
  have base (x : Fin n) : 2*k+1 ≤ d x :=
    pairSeparation P _ works _ _ (Ne.symm (rotateNe hn x))
  have first : (2*k+1)*n ≤ 2*h := by
    have t := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => base x)
    simpa [Nat.mul_comm] using t.trans budget
  refine ⟨first,?_⟩
  by_cases trivial : (k+1)*n-1-h=0
  · rw [trivial];exact abundant G (by omega) (by omega)
  have strengthened (x : Fin n) : 2*k+2 ≤ d x + (if x∈T then 1 else 0) := by
    have lower := base x
    by_cases mem : x∈T
    · simp [mem];omega
    · simp [mem]
      have par : load P x % 2 = load P ((finRotate n).symm x)%2 := by
        simp only [T,diff,B,Finset.mem_union,Finset.mem_sdiff,memMove,Finset.mem_filter,
          Finset.mem_univ,true_and] at mem
        omega
      have cnt := diffCount (pattern P x) (pattern P ((finRotate n).symm x))
      change d x + _ = load P x + load P ((finRotate n).symm x) at cnt
      omega
  have tot := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => strengthened x)
  rw [Finset.sum_add_distrib (f:=d),←cardByIndicators] at tot
  have big : (2*k+2)*n ≤ 2*h+2*(B\move B).card := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at tot
    change n*(2*k+2) ≤ (∑ x, d x)+(diff B (move B)).card at tot
    rw [Nat.mul_comm n,rotateDiff] at tot
    omega
  have room : (k+1)*n-1-h+1 ≤ (B\move B).card := by
    rw [show 2*k+2=2*(k+1) by omega, Nat.mul_assoc] at big
    omega
  obtain ⟨A,sub,sz⟩:=Finset.exists_subset_card_eq room
  refine ⟨A,fun x hx hy => firstOfRuns B x (sub hx) (sub hy),sz,?_⟩
  have small (x) (hx : x∈A\G) : load P x≤k := by
    rcases Finset.mem_sdiff.mp hx with ⟨a,b⟩
    have p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (sub a)).1).2
    have v := cap x;rw [if_neg b] at v;omega
  have unique : (A\G).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    have lb:=pairSeparation P _ works x y ne
    have cnt:=diffCount (pattern P x) (pattern P y)
    have sx:=small x hx;have sy:=small y hy
    unfold load at sx sy;omega
  have total:= Finset.card_sdiff_add_card_inter A G
  omega

end PEqualNP.Outside.L_lib_1864_aux

namespace PEqualNP.Outside.L_lib_1864_aux

def symbol (A : Col n) (e x : Fin n) : Col n :=
  if x=e then ∅ else if x∈A then {(finRotate n).symm x,finRotate n x} else {x}

theorem rotStep (x : Fin n) : (finRotate n x).val=x.val+1 ∨
    (x.val+1=n ∧ (finRotate n x).val=0) := by
  rw [rotateVal]
  by_cases small : x.val+1<n
  · exact Or.inl (Nat.mod_eq_of_lt small)
  · have t : x.val+1=n := by omega
    simp [t]

theorem fourCycle {x : Fin n} (cycle : finRotate n (finRotate n (finRotate n (finRotate n x)))=x) : n≤4 := by
  have a:=rotStep x;have b:=rotStep (finRotate n x)
  have c:=rotStep (finRotate n (finRotate n x))
  have d:=rotStep (finRotate n (finRotate n (finRotate n x)))
  rw [cycle] at d;omega

theorem neighboursNe (hn : 3≤n) (x : Fin n) : (finRotate n).symm x ≠ finRotate n x := by
  intro eq
  have two := (congrArg (finRotate n) eq).symm.trans ((finRotate n).apply_symm_apply x)
  have a:=rotStep x;have b:=rotStep (finRotate n x)
  rw [two] at b;omega

theorem symbolCore {A : Col n} {e : Fin n} (free : independent A)
    (x c : Fin n) (hc : c∈symbol A e x) : c∉A := by
  unfold symbol at hc
  split at hc
  · simpa using hc
  split at hc
  next hx =>
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl
    · intro h; exact free _ h (((finRotate n).apply_symm_apply x).symm ▸ hx)
    · exact free _ hx
  next hx => simpa using (show c=x from Finset.mem_singleton.mp hc) ▸ hx

theorem symbolInjective {A : Col n} {e : Fin n} (he : e∈A) (room : 2*A.card ≤ n) :
    Function.Injective (symbol A e) := by
  have pair {x : Fin n} (hx : x∈A) (xe : x≠e) : (symbol A e x).card=2 := by
    have sz : 2 ≤ A.card := Finset.one_lt_card.mpr ⟨x,hx,e,he,xe⟩
    rw [symbol,if_neg xe,if_pos hx,Finset.card_pair (neighboursNe (by omega) x)]
  have zero (x : Fin n) : (symbol A e x).card=0 ↔ x=e := by
    by_cases xe : x=e
    · simp [symbol,xe]
    by_cases hx : x∈A
    · simp [pair hx xe,xe]
    · simp [symbol,hx,xe]
  intro x y eq
  by_contra ne
  have ce := congrArg Finset.card eq
  have xe : x≠e := by intro t;exact ne (t.trans ((zero y).mp (ce ▸ (zero x).mpr t)).symm)
  have ye : y≠e := by intro t;exact ne (((zero x).mp (ce.symm ▸ (zero y).mpr t)).trans t.symm)
  by_cases hx : x∈A <;> by_cases hy : y∈A
  · have three : 3≤A.card := by
      have sub : {x,y,e} ⊆ A := by simpa [Finset.insert_subset_iff] using And.intro hx (And.intro hy he)
      simpa [ne,xe,ye] using Finset.card_le_card sub
    simp only [symbol,if_neg xe,if_neg ye,if_pos hx,if_pos hy] at eq
    have p : (finRotate n).symm x = finRotate n y := by
      have h : (finRotate n).symm x ∈ ({(finRotate n).symm y,finRotate n y} : Col n) :=
        eq ▸ Finset.mem_insert_self ..
      exact (Finset.mem_insert.mp h).resolve_left (fun q => ne ((finRotate n).symm.injective q))
        |> Finset.mem_singleton.mp
    have s : (finRotate n).symm y = finRotate n x := by
      have h : (finRotate n).symm y ∈ ({(finRotate n).symm x,finRotate n x} : Col n) :=
        eq.symm ▸ Finset.mem_insert_self ..
      exact Finset.mem_singleton.mp ((Finset.mem_insert.mp h).resolve_left (fun q => ne (((finRotate n).symm.injective q).symm)))
    have p' := (congrArg (finRotate n) p).symm.trans ((finRotate n).apply_symm_apply x)
    have s' := (congrArg (finRotate n) s).symm.trans ((finRotate n).apply_symm_apply y)
    have t := fourCycle (x:=x) (by rw [s',p'])
    omega
  · rw [pair hx xe] at ce; simp [symbol,ye,hy] at ce
  · rw [pair hy ye] at ce; simp [symbol,xe,hx] at ce
  · simpa [symbol,xe,ye,hx,hy,ne] using eq

end PEqualNP.Outside.L_lib_1864_aux

namespace PEqualNP.Outside.L_lib_1864_aux

def row (A : Col n) (e c : Fin n) := Finset.univ.filter (fun x => c∈symbol A e x)
@[simp] theorem inRow {A : Col n} {e x c : Fin n} : x∈row A e c ↔ c∈symbol A e x := by simp [row]

theorem rowArc {A : Col n} {e c : Fin n} (he : e∈A) (hc : c∉A) :
    ((row A e c)\move (row A e c)).card≤1 := by
  let R := row A e c
  have core : c∈R := by simp [R,symbol,ne_of_mem_of_not_mem he hc |>.symm,hc]
  have shape (x) (hx : x∈R) : x=(finRotate n).symm c ∨ x=c ∨ x=finRotate n c := by
    change x∈row A e c at hx;rw [inRow] at hx
    unfold symbol at hx
    split at hx
    · simpa using hx
    split at hx
    · rcases Finset.mem_insert.mp hx with eq|eq
      · exact Or.inr (Or.inr (by rw [eq,Equiv.apply_symm_apply]))
      · exact Or.inl (by rw [Finset.mem_singleton.mp eq,Equiv.symm_apply_apply])
    · exact Or.inr (Or.inl (Finset.mem_singleton.mp hx).symm)
  let p := (finRotate n).symm c
  have one (x) (hx : x∈R\move R) : x=if p∈R then p else c := by
    rcases Finset.mem_sdiff.mp hx with ⟨inR,out⟩
    rcases shape x inR with eq|eq|eq
    · change x=p at eq;subst x;simp [inR]
    · subst x;have hp : p∉R := fun h => out ((memMove R c).mpr h)
      simp [hp]
    · subst x;exact (out ((memMoveRot R c).mpr core)).elim
  exact Finset.card_le_one.mpr (fun x hx y hy => (one x hx).trans (one y hy).symm)

theorem chooseSeam {A G : Col n} {q : Nat} (sz : A.card=q+1) (good : q≤(A∩G).card) :
    ∃ e∈A, ∀ x∈A, x≠e → x∈G := by
  have only : (A\G).card≤1 := by have := Finset.card_sdiff_add_card_inter A G;omega
  by_cases sub : A⊆G
  · obtain ⟨e,he⟩:= Finset.card_pos.mp (show 0<A.card by omega)
    exact ⟨e,he,fun x hx _ => sub hx⟩
  · obtain ⟨e,he,bad⟩:=Finset.not_subset.mp sub
    refine ⟨e,he,fun x hx ne => ?_⟩
    by_contra lose
    exact ne (Finset.card_le_one.mp only x (Finset.mem_sdiff.mpr ⟨hx,lose⟩) e (Finset.mem_sdiff.mpr ⟨he,bad⟩))

end PEqualNP.Outside.L_lib_1864_aux

namespace PEqualNP.Outside.L_lib_1864_aux
open scoped BigOperators

abbrev Keys (k : Nat) (A : Col n) := (Fin k × Fin n) ⊕ ↥(Aᶜ : Col n)
def bank (k : Nat) (A : Col n) (e : Fin n) : Keys k A → Col n :=
  Sum.elim (fun z => {z.2}) (fun c => row A e c.val)

theorem bankCounts (k : Nat) (A : Col n) (e : Fin n) (B : Col n → Prop) [DecidablePred B] :
    (Finset.univ.filter (fun j => B (bank k A e j))).card =
    k*(Finset.univ.filter (fun x : Fin n => B {x})).card +
    (Finset.univ.filter (fun c : ↥(Aᶜ : Col n) => B (row A e c.val))).card := by
  simp_rw [cardByIndicators]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [Fintype.sum_sum_type]
  simp_rw [Fintype.sum_prod_type]
  change (∑ _ : Fin k, ∑ x : Fin n, if B {x} then 1 else 0) + _ =
    k*(∑ x : Fin n, if B {x} then 1 else 0) + _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  rfl

theorem nontrivDiff (U : Col n) (non : U.Nonempty) (proper : U≠Finset.univ) :
    2≤(diff U (move U)).card := by
  rw [rotateDiff]
  suffices (U\move U).Nonempty by have := Finset.card_pos.mpr this;omega
  by_contra nh
  have sub : U⊆move U := by
    intro x hx;by_contra hm;exact nh ⟨x,Finset.mem_sdiff.mpr ⟨hx,hm⟩⟩
  have eq : U=move U := Finset.eq_of_subset_of_card_le sub (by simp [move])
  have step {x : Fin n} (h : x∈U) : finRotate n x∈U := eq.symm ▸ (memMoveRot U x).mpr h
  obtain ⟨x,hx⟩:=non
  haveI := x.neZero
  have all (i : Nat) : (finRotate n)^[i] x∈U := by
    induction i with
    | zero => exact hx
    | succ i ih => rw [Function.iterate_succ_apply'];exact step ih
  apply proper
  apply Finset.eq_univ_of_forall
  intro y
  have h:=all (y-x).val
  rw [←finCycle_eq_finRotate_iterate,finCycle_apply] at h
  simpa [add_comm x,sub_add_cancel] using h

def flips (U C : Col n) := (U∩C).card % 2≠(move U∩C).card % 2
instance (U C : Col n) : Decidable (flips U C) := inferInstanceAs (Decidable (_≠_))

theorem flipsSingle (U : Col n) (x : Fin n) : flips U {x} ↔ x∈diff U (move U) := by
  unfold flips
  by_cases a : x∈U <;> by_cases b : x∈move U <;>
    simp [Finset.inter_singleton_of_mem,Finset.inter_singleton_of_notMem,diff,a,b]

theorem bankWorks {k : Nat} {A : Col n} {e : Fin n} (hk : 0<k) (free : independent A)
    (he : e∈A) (room : 2*A.card≤n) (U : Col n) (non : U.Nonempty) (proper : U≠Finset.univ) :
    2*k+1 ≤ score (bank k A e) U := by
  change _ ≤ (Finset.univ.filter (fun j => flips U (bank k A e j))).card
  rw [bankCounts]
  have sing : Finset.univ.filter (fun x : Fin n => flips U {x})=diff U (move U) := by
    ext;simp [flipsSingle]
  rw [sing]
  have two := nontrivDiff U non proper
  by_cases big : 3≤(diff U (move U)).card
  · have := Nat.mul_le_mul_left k big;omega
  have sz : (diff U (move U)).card=2 := by omega
  obtain ⟨x,y,ne,ends⟩:= Finset.card_eq_two.mp sz
  have unequal := (symbolInjective he room).ne ne
  obtain ⟨c,mismatch⟩ : ∃ c, ¬(c∈symbol A e x ↔ c∈symbol A e y) := by
    by_contra! same; exact unequal (Finset.ext same)
  have core : c∉A := by
    by_cases m : c∈symbol A e x
    · exact symbolCore free x c m
    · exact symbolCore (e:=e) free y c (by tauto)
  let i : ↥(Aᶜ : Col n) := ⟨c,Finset.mem_compl.mpr core⟩
  have contributes : flips U (row A e i.val) := by
    apply (pairTest ne _ _ ends).mpr
    simpa only [inRow,i] using mismatch
  have pos : 0 < (Finset.univ.filter (fun j : ↥(Aᶜ : Col n) => flips U (row A e j.val))).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,contributes⟩⟩
  rw [sz];omega

end PEqualNP.Outside.L_lib_1864_aux

namespace PEqualNP.Outside.L_lib_1864_aux

theorem bankLoad {k : Nat} {A G : Col n} {e : Fin n} (free : independent A)
    (extras : ∀ x∈A, x≠e → x∈G) (x : Fin n) :
    load (bank k A e) x ≤ k+1+(if x∈G then 1 else 0) := by
  unfold load pattern
  rw [bankCounts (B:=fun C => x∈C)]
  have singles : (Finset.univ.filter (fun y : Fin n => x∈({y} : Col n)))={x} := by
    ext y;simp [eq_comm]
  rw [singles,Finset.card_singleton,Nat.mul_one]
  have size : (Finset.univ.filter (fun c : ↥(Aᶜ : Col n) => x∈row A e c.val)).card =
      (symbol A e x).card := by
    let F := Finset.univ.filter (fun c : ↥(Aᶜ : Col n) => x∈row A e c.val)
    have eq : F.map (Function.Embedding.subtype _) = symbol A e x := by
      ext c
      constructor
      · rintro hc;obtain ⟨v,hv,rfl⟩:=Finset.mem_map.mp hc
        exact inRow.mp (Finset.mem_filter.mp hv).2
      · intro hc
        let v : ↥(Aᶜ : Col n) := ⟨c,Finset.mem_compl.mpr (symbolCore free x c hc)⟩
        exact Finset.mem_map.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,inRow.mpr hc⟩,rfl⟩
    rw [←eq,Finset.card_map]
  rw [size]
  by_cases xe : x=e
  · simp [symbol,xe] <;> omega
  by_cases hx : x∈A
  · rw [symbol,if_neg xe,if_pos hx,if_pos (extras x hx xe)]
    have := Finset.card_insert_le ((finRotate n).symm x) {finRotate n x}
    simp only [Finset.card_singleton] at this;omega
  · simp [symbol,xe,hx]

def realizes (n k h : Nat) (G : Col n) := ∃ P : Fin h → Col n,
    (∀ j, ((P j)\move (P j)).card≤1) ∧
    (∀ x, load P x ≤ k+1+(if x∈G then 1 else 0)) ∧
    ∀ U : Col n, U.Nonempty → U≠Finset.univ → 2*k+1 ≤ score P U

theorem pad {J : Type} [Fintype J] [DecidableEq J] (P : J → Col n) (lim : Fintype.card J≤h) :
    ∃ Q : Fin h → Col n, (∀ i, (∃ j, Q i=P j) ∨ Q i=∅) ∧
    ∀ (B : Col n → Prop) [DecidablePred B], ¬B ∅ →
      (Finset.univ.filter (fun i => B (Q i))).card=(Finset.univ.filter (fun j => B (P j))).card := by
  classical
  let emb := (Fintype.equivFin J).toEmbedding.trans (Fin.castLEEmb lim)
  let Q := fun i => if ex : ∃ j, emb j=i then P ex.choose else ∅
  have atJ (j) : Q (emb j)=P j := by
    dsimp only [Q];rw [dif_pos (show ∃ t, emb t=emb j from ⟨j,rfl⟩)]
    congr 1
    apply emb.injective
    exact (show ∃ t, emb t=emb j from ⟨j,rfl⟩).choose_spec
  refine ⟨Q,fun i => ?_,?_⟩
  · by_cases ex : ∃ j, emb j=i
    · obtain ⟨j,rfl⟩:=ex;exact Or.inl ⟨j,atJ j⟩
    · exact Or.inr (dif_neg ex)
  · intro B inst no
    have eq : Finset.univ.filter (fun i => B (Q i))=(Finset.univ.filter (fun j => B (P j))).map emb := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_map,Finset.mem_univ,true_and]
      constructor
      · intro good
        by_cases ex : ∃ j, emb j=i
        · obtain ⟨j,rfl⟩:=ex;exact ⟨j,atJ j ▸ good,rfl⟩
        · exact (no ((dif_neg ex : Q i=∅) ▸ good)).elim
      · rintro ⟨j,hj,rfl⟩;rwa [atJ]
    rw [eq,Finset.card_map]

theorem roomOfLength {n k h : Nat} (hn : 2≤n) (len : (2*k+1)*n≤2*h) :
    2*(((k+1)*n-1-h)+1)≤n := by
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at len ⊢
  omega

theorem bankEquivalence {n k h : Nat} (hn : 2≤n) (hk : 0<k) (G : Col n) :
    realizes n k h G ↔ (2*k+1)*n≤2*h ∧ pool ((k+1)*n-1-h) G := by
  constructor
  · rintro ⟨P,arcs,cap,works⟩;exact necessary hn G P arcs cap works
  · rintro ⟨len,A,free,sz,good⟩
    obtain ⟨e,he,extras⟩:=chooseSeam sz good
    have room : 2*A.card≤n := sz ▸ roomOfLength hn len
    have fits : Fintype.card (Keys k A)≤h := by
      simp only [Keys,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Finset.card_compl]
      simp only [Nat.add_mul,Nat.one_mul] at sz
      omega
    obtain ⟨Q,types,counts⟩:=pad (bank k A e) fits
    refine ⟨Q,fun i => ?_,fun x => ?_,fun U non proper => ?_⟩
    · rcases types i with ⟨j,hj⟩|empty
      · rw [hj];rcases j with j|c
        · exact (Finset.card_le_card (Finset.sdiff_subset : _ ⊆ ({j.2} : Col n))).trans (by simp)
        · exact rowArc he (Finset.mem_compl.mp c.property)
      · simp [empty]
    · unfold load pattern
      rw [counts (fun C => x∈C) (by simp)]
      exact bankLoad free extras x
    · change _ ≤ (Finset.univ.filter (fun j => flips U (Q j))).card
      rw [counts (flips U) (by simp [flips])]
      exact bankWorks hk free he room U non proper
end PEqualNP.Outside.L_lib_1864_aux

namespace PEqualNP.Outside.L_lib_1864_aux

def actual (k h f : Nat) (S : Col n) := ∀ D⊆S, D.card≤f → realizes n k h (S\D)

theorem actualIff {n k h f : Nat} (hn : 2≤n) (hk : 0<k) (S : Col n) :
    actual k h f S ↔ (2*k+1)*n≤2*h ∧ resilient ((k+1)*n-1-h) f S := by
  constructor
  · intro all
    have one := (bankEquivalence hn hk _).mp (all ∅ (Finset.empty_subset _) (by simp))
    exact ⟨one.1,fun D sub small => ((bankEquivalence hn hk _).mp (all D sub small)).2⟩
  · rintro ⟨len,res⟩ D sub small;exact (bankEquivalence hn hk _).mpr ⟨len,res D sub small⟩

theorem solution {n k h a f : Nat} (hn : 2≤n) (hk : 0<k) (ha : a≤n) :
    ((∀ S : Col n, S.card=a → actual k h f S) ↔
      (2*k+1)*n≤2*h ∧ ((k+1)*n-1-h=0 ∨ 2*((k+1)*n-1-h)-1+f≤a)) ∧
    (4≤n → n % 2=0 → 2*h=(2*k+1)*n →
      ((∃ S : Col n, S.card=a ∧ actual k h f S) ↔ f≤3 ∧ f+1+(n/2-2)*((f+2)/2)≤a)) := by
  constructor
  · constructor
    · intro all
      have one:= (actualIff hn hk _).mp (all (initialSegment n a) (initialSegmentCard ha))
      exact ⟨one.1,(uniform ha (roomOfLength hn one.1)).mp (fun S sz => ((actualIff hn hk S).mp (all S sz)).2)⟩
    · rintro ⟨len,bound⟩ S sz
      exact (actualIff hn hk S).mpr ⟨len,(uniform ha (roomOfLength hn len)).mpr bound S sz⟩
  · intro four even shortest
    obtain ⟨u,eu⟩ : ∃ u, n=2*u := ⟨n/2,by omega⟩
    subst n
    have q : (k+1)*(2*u)-1-h=u-1 := by
      simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at shortest ⊢
      omega
    simp only [actualIff hn hk,←shortest,le_refl,true_and,q]
    have eq : 2*u/2=u := by omega
    rw [eq];exact existsEven (by omega) ha

noncomputable def chooseFilter {α : Type*} (p : α → Prop) (s : Finset α) :=
  @Finset.filter α p (Classical.decPred _) s
theorem normFilter {α : Type*} (p : α → Prop) (d : DecidablePred p) (s : Finset α) :
    @Finset.filter α p d s=chooseFilter p s := by ext;simp [chooseFilter]
noncomputable def standardDiff {α : Type*} (a b : Finset α) := @SDiff.sdiff _ (@Finset.instSDiff α (Classical.decEq α)) a b
theorem normDiff {α : Type*} (d : DecidableEq α) (a b : Finset α) :
    @SDiff.sdiff _ (@Finset.instSDiff α d) a b = standardDiff a b := by
  rw [Subsingleton.elim d (Classical.decEq α)];rfl
noncomputable def standardMeet {α : Type*} (a b : Finset α) := @Min.min _ (@Finset.instMin α (Classical.decEq α)) a b
theorem normMeet {α : Type*} (d : DecidableEq α) (a b : Finset α) :
    @Min.min _ (@Finset.instMin α d) a b = standardMeet a b := by
  rw [Subsingleton.elim d (Classical.decEq α)];rfl
noncomputable def standardIf (p : Prop) (a b : Nat) := @ite Nat p (Classical.propDecidable p) a b
theorem normIf (p : Prop) (d : Decidable p) (a b : Nat) :
    @ite Nat p d a b=standardIf p a b := by rw [Subsingleton.elim d (Classical.propDecidable p)];rfl
end PEqualNP.Outside.L_lib_1864_aux

open PEqualNP.Outside.L_lib_1864_aux in
theorem PEqualNP.Outside.L_lib_1864 : letI : ∀ p : Prop, Decidable p := Classical.propDecidable
∀ n k h a f : Nat, 2 ≤ n → 0 < k → a ≤ n →
  let Col := Finset (Fin n)
  let shift := fun U : Col => Finset.univ.filter (fun x : Fin n =>
    ∃ y ∈ U, x.val = (y.val+1) % n)
  let r := 2*k+1
  let q := (k+1)*n-1-h
  let robust := fun S : Col => ∀ D ∈ S.powerset, D.card ≤ f →
    ∃ P : Fin h → Col, (∀ j, ((P j) \ shift (P j)).card ≤ 1) ∧
      (∀ x, (Finset.univ.filter (fun j => x ∈ P j)).card ≤ k+1+(if x ∈ S \ D then 1 else 0)) ∧
      ∀ U : Col, U.Nonempty → U ≠ Finset.univ →
        r ≤ (Finset.univ.filter (fun j =>
          (U ∩ P j).card % 2 ≠ (shift U ∩ P j).card % 2)).card
  ((∀ S : Col, S.card = a → robust S) ↔
    r*n ≤ 2*h ∧ (q = 0 ∨ 2*q-1+f ≤ a)) ∧
  (4 ≤ n → n % 2 = 0 → 2*h = r*n →
    ((∃ S : Col, S.card = a ∧ robust S) ↔
      f ≤ 3 ∧ f+1+(n/2-2)*((f+2)/2) ≤ a)) := by
  intro n k h a f hn hk ha
  dsimp only
  have ans := solution (h:=h) (f:=f) hn hk ha
  simpa only [actual,realizes,load,pattern,score,Finset.mem_powerset,moveSpec,normFilter,normDiff,normMeet,normIf] using ans
