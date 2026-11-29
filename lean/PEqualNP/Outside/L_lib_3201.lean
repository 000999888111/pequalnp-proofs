import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_3201_aux

section

namespace L3201
open Finset
abbrev F := ZMod 2
theorem twice (x : F) : x+x=0 := by revert x; decide
theorem switch (x y : F) : x+y=0 ↔ x=y := by revert x y; decide
variable {V A D : Type*} [DecidableEq V]
def Code (g : V → A) (c : V → D) (z : V → F) : Prop :=
  ∃ a : A → F, ∃ d : D → F, ∀ v, z v = a (g v) + d (c v)
def Exact (S : Finset V) (g : V → A) (c : V → D) : Prop :=
  ∀ z, Code g c z ↔ ∑ v ∈ S, z v = 0

omit [DecidableEq V] in
theorem exactSwap {S : Finset V} {g : V → A} {c : V → D} (H : Exact S g c) : Exact S c g := by
  intro z
  rw [← H z]
  constructor <;> rintro ⟨a,d,h⟩ <;> exact ⟨d,a,fun v => (h v).trans (add_comm ..)⟩

def delta (w : V) (v : V) : F := if w=v then 1 else 0
theorem delta_sum (S : Finset V) (w : V) : ∑ v ∈ S, delta w v = if w ∈ S then 1 else 0 := by
  classical
  simp [delta]
theorem pairCode {S : Finset V} {g : V → A} {c : V → D} (H : Exact S g c) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) : Code g c (fun j => delta u j + delta v j) := by
  apply (H _).mpr
  simp [Finset.sum_add_distrib,delta_sum,hu,hv,twice]

omit [DecidableEq V] in
theorem dotClosed {g : V → A} {c : V → D} (p : A) {x y : V → F}
    (hx : Code g c x) (hy : Code g c y)
    (sx : ∀ v, g v ≠ p → x v = 0) (sy : ∀ v, g v ≠ p → y v = 0) :
    Code g c (fun v => x v * y v) := by
  obtain ⟨a,d,ha⟩ := hx
  obtain ⟨b,e,hb⟩ := hy
  refine ⟨fun i => (a i+a p)*(b i+b p),fun j => (d j+a p)*(e j+b p),?_⟩
  intro v
  dsimp only
  have norm (i j k : F) : (i+k)+(j+k)=i+j := by revert i j k; decide
  have hA : (a (g v)+a p)+(d (c v)+a p)=x v := (norm ..).trans (ha v).symm
  have hB : (b (g v)+b p)+(e (c v)+b p)=y v := (norm ..).trans (hb v).symm
  by_cases hg : g v = p
  · simp only [hg,twice,zero_add,zero_mul] at hA hB ⊢
    simp_all
  · rw [sx v hg] at hA
    rw [sy v hg] at hB
    rw [(switch ..).mp hA,(switch ..).mp hB,twice,sx v hg,sy v hg,zero_mul]

theorem fiber_two [DecidableEq A] {S : Finset V} {g : V → A} {c : V → D}
    (H : Exact S g c) (p : A) (nonempty : ∃ v ∈ S, g v=p) :
    (S.filter (fun v => g v=p)).card = 2 := by
  classical
  let T := S.filter (fun v => g v=p)
  obtain ⟨u,hu,hg⟩ := nonempty
  have pos : 0 < T.card := card_pos.mpr ⟨u,by simp [T,hu,hg]⟩
  have C : Code g c (fun v => if g v=p then 1 else 0) :=
    ⟨fun i => if i=p then 1 else 0,fun _ => 0,fun _ => by simp⟩
  have eq := (H _).mp C
  have ev : (T.card : F)=0 := by simpa [T,Finset.sum_boole] using eq
  have le : T.card ≤ 2 := by
    by_contra! large
    obtain ⟨a,b,d,ha,hb,hd,hab,had,hbd⟩ := Finset.two_lt_card_iff.mp large
    obtain ⟨ha,ga⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,gb⟩ := Finset.mem_filter.mp hb
    obtain ⟨hd,gd⟩ := Finset.mem_filter.mp hd
    have vanish (v : V) (hh : g v ≠ p) (j : V) (hj : g j = p) : delta j v = 0 := by
      have ne : j ≠ v := fun e => hh (e ▸ hj)
      simp [delta,ne]
    have prod := dotClosed p (pairCode H ha hb) (pairCode H ha hd)
      (fun v hh => by rw [vanish v hh a ga,vanish v hh b gb,zero_add])
      (fun v hh => by rw [vanish v hh a ga,vanish v hh d gd,zero_add])
    have ee : (fun v => (delta a v + delta b v) * (delta a v + delta d v)) = delta a := by
      funext v; by_cases e : a=v
      · subst v; simp [delta,hab.symm,had.symm]
      · by_cases e' : b=v
        · subst v; simp [delta,e,hbd.symm]
        · simp [delta,e,e']
    rw [ee] at prod
    have := (H _).mp prod
    simp [delta_sum,ha] at this
  have ne : T.card ≠ 1 := by intro h; rw [h] at ev; norm_num at ev
  change T.card=2
  omega

theorem homogeneous {S : Finset V} {g : V → A} {c : V → D} (H : Exact S g c)
    {a : A → F} {d : D → F} (same : ∀ v ∈ S, a (g v) = d (c v)) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) : a (g u) = a (g v) := by
  classical
  obtain ⟨b,e,he⟩ := pairCode H hu hv
  let z := fun t => a (g t)*b (g t) + d (c t)*e (c t)
  have hz : Code g c z := ⟨fun i => a i * b i,fun j => d j * e j, fun _ => rfl⟩
  have eq : ∑ t ∈ S, z t = ∑ t ∈ S, (a (g t)*delta u t + a (g t)*delta v t) := by
    apply Finset.sum_congr rfl
    intro t ht
    dsimp [z]
    rw [← same t ht,← mul_add,← he t,mul_add]
  have res := (H _).mp hz
  rw [eq,Finset.sum_add_distrib] at res
  simp [delta,hu,hv] at res
  exact (switch ..).mp res

end L3201

namespace L3201
open Finset SimpleGraph
variable {V A H : Type*} [DecidableEq V]
def bit (b : Bool) : F := if b then 1 else 0
def unbit (x : F) : Bool := decide (x=1)
theorem bit_inv : ∀ x, bit (unbit x)=x := by decide
theorem bit_inj : Function.Injective bit := by intro a b; cases a <;> cases b <;> decide
theorem bit_xor : ∀ a b, bit (Bool.xor a b)=bit a+bit b := by decide
omit [DecidableEq V] in
theorem counted (S : Finset V) (x : V → Bool) :
    (↑(S.filter (fun v => x v=true)).card : F) = ∑ v ∈ S, bit (x v) := by
  classical
  simp [bit]
def Yes (g : V → A) (J : SimpleGraph (V ⊕ H)) (x : V → Bool) : Prop :=
  ∃ (a : A → Bool) (f : V ⊕ H → Bool),
    (∀ v, f (.inl v) = Bool.xor (x v) (a (g v))) ∧ ∀ u v, J.Adj u v → f u ≠ f v

def cc (J : SimpleGraph (V ⊕ H)) (v : V) := J.connectedComponentMk (.inl v)

omit [DecidableEq V] in
theorem affine {g : V → A} (J : SimpleGraph (V ⊕ H)) (f₀ : V ⊕ H → Bool)
    (proper : ∀ u v, J.Adj u v → f₀ u ≠ f₀ v) (z : V → F) :
    Yes g J (fun v => unbit (z v+bit (f₀ (.inl v)))) ↔ Code g (cc J) z := by
  constructor
  · rintro ⟨a,f,hf,he⟩
    let diff := fun v => bit (f v)+bit (f₀ v)
    have edge {u v} (e : J.Adj u v) : diff u=diff v := by
      have k : ∀ (x y a b : Bool), x ≠ y → a ≠ b → bit x+bit a=bit y+bit b := by decide
      exact k _ _ _ _ (he u v e) (proper u v e)
    have path {u v} (w : J.Walk u v) : diff u=diff v := by
      induction w with
      | nil => rfl
      | cons e w ih => exact (edge e).trans ih
    let d := SimpleGraph.ConnectedComponent.lift diff (fun _ _ w _ => path w)
    refine ⟨fun i => bit (a i), d, fun v => ?_⟩
    change z v = bit (a (g v)) + (bit (f (.inl v))+bit (f₀ (.inl v)))
    rw [hf,bit_xor,bit_inv]
    have law : ∀ x y t : F, x = t+(x+y+t+y) := by decide
    exact law ..
  · rintro ⟨a,d,h⟩
    refine ⟨fun i => unbit (a i),fun t => unbit (bit (f₀ t)+d (J.connectedComponentMk t)),?_,?_⟩
    · intro v
      apply bit_inj
      rw [bit_inv,bit_xor,bit_inv,bit_inv,h]
      have law : ∀ x y t : F, x+y=t+y+x+t := by decide
      exact law ..
    · intro u v e eq
      have h := congrArg bit eq
      simp only [bit_inv,SimpleGraph.ConnectedComponent.sound e.reachable] at h
      exact proper u v e (bit_inj (add_right_cancel h))

theorem model {S : Finset V} (hs : S.Nonempty) {g : V → A} (J : SimpleGraph (V ⊕ H))
    (b : F) (rep : ∀ x, Yes g J x ↔ ∑ v ∈ S, bit (x v)=b) :
    Exact S g (cc J) ∧ ∃ f : V ⊕ H → Bool, (∀ u v, J.Adj u v → f u ≠ f v) ∧
      ∑ v ∈ S, bit (f (.inl v)) = b := by
  classical
  obtain ⟨u,hu⟩ := hs
  let x := fun v => unbit (if u=v then b else 0)
  have hx : ∑ v ∈ S, bit (x v) = b := by simp [x,bit_inv,hu]
  obtain ⟨_,f,_,proper⟩ := (rep x).mpr hx
  have hb : ∑ v ∈ S, bit (f (.inl v)) = b :=
    (rep _).mp ⟨fun _ => false,f,fun _ => by simp,proper⟩
  refine ⟨?_,f,proper,hb⟩
  intro z
  rw [← affine J f proper z,rep]
  simp [bit_inv,Finset.sum_add_distrib,hb]

end L3201

namespace L3201
open Finset SimpleGraph
variable {V A H : Type*} [DecidableEq V] [DecidableEq A]

theorem offInactive {S : Finset V} {g : V → A} {J : SimpleGraph (V ⊕ H)}
    (P : Exact S g (cc J)) {u t : V} (hu : u∈S) (ht : t∉S) (hc : cc J t = cc J u) :
    g t ∉ S.image g := by
  classical
  rintro active
  obtain ⟨r,hr,gr⟩ := Finset.mem_image.mp active
  have cod : Code g (cc J) (delta t) := (P _).mpr (by simp [delta_sum,ht])
  obtain ⟨a,d,e⟩ := cod
  have same (v : V) (hv : v∈S) : a (g v) = d (cc J v) := by
    apply (switch ..).mp
    rw [←e]; simp [delta,show t≠v by rintro rfl; contradiction]
  have full := homogeneous P same hr hu
  have different := e t
  have zero := e u
  have ne : t≠u := fun k => ht (k ▸ hu)
  rw [gr] at full
  rw [full,hc] at different
  simp [delta] at different
  simp [delta,ne] at zero
  exact zero_ne_one (zero.trans different.symm)

omit [DecidableEq V] in
theorem doubleImage {S : Finset V} {g : V → A} (pairs : ∀ i ∈ S.image g,
    (S.filter (fun v => g v=i)).card=2) : S.card = 2*(S.image g).card := by
  classical
  have h := Finset.sum_card_fiberwise_eq_card_filter S (S.image g) g
  have eq : (S.filter fun v => g v ∈ S.image g)=S :=
    Finset.filter_eq_self.mpr fun _ hv => Finset.mem_image_of_mem g hv
  rw [eq] at h
  calc
    S.card = ∑ i ∈ S.image g, (S.filter (fun v => g v=i)).card := h.symm
    _ = ∑ _i ∈ S.image g, 2 := Finset.sum_congr rfl pairs
    _ = _ := by simp [Nat.mul_comm]

def physical (S : Finset V) : Finset (V ⊕ H) := S.map ⟨Sum.inl,Sum.inl_injective⟩

theorem touched {S : Finset V} {J : SimpleGraph (V ⊕ H)}
    [DecidableEq J.ConnectedComponent]
    (pairs : ∀ q ∈ S.image (cc J), (S.filter (fun v => cc J v=q)).card=2)
    {u : V} (hu : u∈S) : ∃ w, J.Adj (.inl u) w := by
  classical
  let q := cc J u
  have h := pairs q (Finset.mem_image_of_mem _ hu)
  obtain ⟨a,b,ne,eq⟩ := Finset.card_eq_two.mp h
  have inF : u∈S.filter (fun v => cc J v=q) := by simp [q,hu]
  rw [eq] at inF
  have one (x : V) (hx : x ∈ ({a,b} : Finset V)) : cc J x=q := by
    rw [←eq] at hx; exact (Finset.mem_filter.mp hx).2
  have ab : cc J a=cc J b := (one a (by simp)).trans (one b (by simp)).symm
  have cn : J.Reachable (.inl a) (.inl b) := SimpleGraph.ConnectedComponent.exact ab
  have notsame : (Sum.inl a : V ⊕ H) ≠ Sum.inl b := fun e => ne (Sum.inl.inj e)
  rcases Finset.mem_insert.mp inF with rfl|hb
  · exact cn.nonempty_neighborSet_left notsame
  · rcases Finset.mem_singleton.mp hb with rfl
    exact cn.nonempty_neighborSet_right notsame

theorem closedParity {S : Finset V} {J : SimpleGraph (V ⊕ H)}
    [DecidableEq J.ConnectedComponent]
    (pairs : ∀ q ∈ S.image (cc J), (S.filter (fun v => cc J v=q)).card=2)
    (closed : ∀ u∈S, ∀ w, J.Adj (.inl u) w → w∈physical S)
    {f : V ⊕ H → Bool} (proper : ∀ u v, J.Adj u v → f u ≠ f v) :
    ∑ u ∈ S, bit (f (.inl u)) = ((S.image (cc J)).card : F) := by
  classical
  let c := cc J
  have slice (q : J.ConnectedComponent) (hq : q ∈ S.image c) :
      ∑ u ∈ S.filter (fun v => c v=q), bit (f (.inl u)) = 1 := by
    obtain ⟨a,b,ne,eq⟩ := Finset.card_eq_two.mp (pairs q hq)
    have both (v : V) (hv : v=a ∨ v=b) : v∈S ∧ c v=q := by
      apply Finset.mem_filter.mp
      rw [eq]; simp [hv]
    obtain ⟨ha,ca⟩ := both a (Or.inl rfl)
    obtain ⟨w,hw⟩ := touched pairs ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp (closed a ha w hw)
    have here : c t=q := (SimpleGraph.ConnectedComponent.sound hw.reachable).symm.trans ca
    have inF : t∈S.filter (fun v => c v=q) := Finset.mem_filter.mpr ⟨ht,here⟩
    rw [eq] at inF
    have tb : t=b := by
      rcases Finset.mem_insert.mp inF with rfl|hb
      · exact (J.irrefl hw).elim
      · exact Finset.mem_singleton.mp hb
    subst t
    have diff := proper _ _ hw
    have rule : ∀ a b : Bool, a ≠ b → bit a + bit b = 1 := by decide
    rw [eq,Finset.sum_pair ne]; exact rule _ _ diff
  calc
    _ = ∑ q ∈ S.image c, ∑ u ∈ S.filter (fun v => c v=q), bit (f (.inl u)) :=
      (Finset.sum_fiberwise_of_maps_to (fun _ hv => Finset.mem_image_of_mem c hv) _).symm
    _ = ∑ _q ∈ S.image c, (1:F) := Finset.sum_congr rfl slice
    _ = _ := by simp [c]

theorem budget {T : Type*} [Fintype T] [DecidableEq T] (J : SimpleGraph T) (U : Finset T)
    (hit : ∀ u ∈ U, ∃ w, J.Adj u w) : U.card ≤ 2*J.edgeSet.ncard := by
  classical
  calc
    U.card = ∑ _i ∈ U, 1 := by simp
    _ ≤ ∑ i ∈ U, J.degree i := Finset.sum_le_sum (fun i hi => (J.degree_pos_iff_exists_adj i).mpr (hit i hi))
    _ ≤ ∑ i, J.degree i := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = 2*J.edgeFinset.card := J.sum_degrees_eq_twice_card_edges
    _ = _ := by rw [← J.coe_edgeFinset,Set.ncard_coe_finset]

end L3201

namespace L3201
open Finset SimpleGraph

theorem necessityCore {n k h m : ℕ} (g : Fin n → Fin k) (S : Finset (Fin n)) (b : Fin 2)
    (hs : S.Nonempty) (J : SimpleGraph (Fin n ⊕ Fin h)) (bound : J.edgeSet.ncard ≤ m)
    (repr : ∀ x, Yes g J x ↔ (S.filter (fun v => x v=true)).card % 2 = b.val) :
    (∀ i ∈ S.image g, (S.filter (fun v => g v=i)).card=2) ∧
    (S.image g).card + (if (S.image g).card % 2 = b.val then 0 else 1) ≤ m ∧
    ((if (S.image g).card % 2 = b.val then 0 else 1 : ℕ) = 0 ∨ 0 < h ∨ ∃ v, g v ∉ S.image g) := by
  classical
  have modRep x : Yes g J x ↔ ∑ v ∈ S, bit (x v) = (b.val : F) := by
    rw [repr,← counted,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt b.isLt]
  obtain ⟨P,f,proper,hf⟩ := model hs J _ modRep
  have pairs i (hi : i ∈ S.image g) := fiber_two P i (Finset.mem_image.mp hi)
  have cps q (hq : q ∈ S.image (cc J)) := fiber_two (exactSwap P) q (Finset.mem_image.mp hq)
  have cardG := doubleImage pairs
  have cardC := doubleImage cps
  let U := (physical S : Finset (Fin n ⊕ Fin h))
  have cardU : U.card = S.card := Finset.card_map _
  have hit (w : Fin n ⊕ Fin h) (hw : w∈U) : ∃ t, J.Adj w t := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hw
    exact touched cps hu
  have lower := budget J U hit
  rw [cardU] at lower
  refine ⟨pairs,?_⟩
  by_cases good : (S.image g).card % 2 = b.val
  · simp only [ite_eq_left good,add_zero, true_or, and_true]
    omega
  simp only [ite_eq_right good,one_ne_zero,false_or]
  have exits : ∃ u ∈ S, ∃ w, J.Adj (.inl u) w ∧ w∉U := by
    by_contra! cl
    have pc := closedParity cps cl proper
    rw [hf] at pc
    have sameCard : (S.image (cc J)).card = (S.image g).card := by omega
    rw [sameCard,ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt b.isLt] at pc
    exact good pc.symm
  obtain ⟨u,hu,w,hw,out⟩ := exits
  have bill := budget J (insert w U) (fun t ht => by
    rcases Finset.mem_insert.mp ht with rfl|h'
    · exact ⟨_,hw.symm⟩
    · exact hit t h')
  rw [Finset.card_insert_of_notMem out,cardU] at bill
  refine ⟨by omega,?_⟩
  cases w with
  | inr a => exact Or.inl (Fin.pos a)
  | inl t =>
    have ht : t ∉ S := by
      intro p
      apply out
      exact Finset.mem_map.mpr ⟨t,p,rfl⟩
    have same : cc J t=cc J u := (SimpleGraph.ConnectedComponent.sound hw.reachable).symm
    exact Or.inr ⟨t,offInactive P hu ht same⟩

end L3201

theorem L3201.necessary : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n k : Nat, ∀ (g : Fin n → Fin k) (S : Finset (Fin n)) (b : Fin 2), S.Nonempty →
  let V := Fin n
  let active := Finset.univ.filter (fun i : Fin k => ∃ v ∈ S, g v = i)
  let s := active.card
  let extra := if s % 2 = b.val then 0 else 1
  let yes := fun {h : Nat} (J : SimpleGraph (V ⊕ Fin h)) (x : V → Bool) =>
    ∃ (flip : Fin k → Bool) (f : (V ⊕ Fin h) → Bool),
      (∀ v : V, f (Sum.inl v) = Bool.xor (x v) (flip (g v))) ∧
      ∀ u v, J.Adj u v → f u ≠ f v
  ∀ h m : Nat,
    (∃ J : SimpleGraph (V ⊕ Fin h), J.edgeSet.ncard ≤ m ∧
      ∀ x : V → Bool, yes J x ↔ (S.filter (fun v => x v = true)).card % 2 = b.val) →
    (∀ i ∈ active, (S.filter (fun v => g v = i)).card = 2) ∧
      s + extra ≤ m ∧ (extra = 0 ∨ 0 < h ∨ ∃ v : V, g v ∉ active)) := by
  classical
  intro n k g S b hs
  dsimp only
  intro h m inputs
  obtain ⟨J,bound,rep⟩ := inputs
  have act : (@Finset.filter _ (fun i : Fin k => ∃ v ∈ S, g v=i) (fun _ => Classical.propDecidable _) Finset.univ) = S.image g := by
    ext i; simp
  rw [act]
  have core := L3201.necessityCore g S b hs J bound (fun x => by
    rw [← Finset.filter_congr_decidable S (fun v => x v=true) (fun _ => Classical.propDecidable _)]
    exact rep x)
  refine ⟨fun i hi => ?_,?_⟩
  · rw [Finset.filter_congr_decidable S (fun v => g v=i) (fun _ => Classical.propDecidable _)]
    exact core.1 i hi
  · by_cases h : (S.image g).card % 2=b.val
    · simpa [h] using core.2
    · simpa [h] using core.2

end

section

namespace Block3201Sufficient
open Finset

theorem cycle_soluble {G : Type*} [AddCommGroup G] {d : ℕ} (req : Fin d → G) :
    (∃ phase : Fin d → G, ∀ i, phase (finRotate d i) - phase i = req i) ↔
      ∑ i, req i = 0 := by
  constructor
  · rintro ⟨phase, heq⟩
    calc
      ∑ i, req i = (∑ i, phase (finRotate d i)) - ∑ i, phase i := by
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun i _ => (heq i).symm
      _ = 0 := by rw [Equiv.sum_comp (finRotate d) phase, sub_self]
  · intro total
    cases d with
    | zero => exact ⟨fun i => i.elim0, fun i => i.elim0⟩
    | succ d =>
      let ext (j : ℕ) : G := if h : j < d+1 then req ⟨j,h⟩ else 0
      let integral (i : ℕ) : G := ∑ j ∈ range i, ext j
      have opened (i : Fin (d+1)) : integral (i.val+1) = integral i.val + req i := by
        simp only [integral, sum_range_succ, ext, dite_eq_left i.isLt, Fin.eta]
      have closed : integral (d+1) = 0 := by
        rw [show integral (d+1) = ∑ i : Fin (d+1), ext i.val from
          (Fin.sum_univ_eq_sum_range ext _).symm]
        have as_eq : (∑ i : Fin (d+1), ext i.val) = ∑ i, req i := by
          exact sum_congr rfl (fun i _ => by simp only [ext,dite_eq_left i.isLt,Fin.eta])
        exact as_eq.trans total
      refine ⟨fun i => integral i.val, fun i => ?_⟩
      by_cases hi : i = Fin.last d
      · subst i
        have first : integral 0 = 0 := by simp [integral]
        have last : integral (d+1) = integral d + req (Fin.last d) := opened (Fin.last d)
        simp only [finRotate_last, Fin.val_zero, Fin.val_last, first]
        rw [sub_eq_iff_eq_add, add_comm]
        exact closed.symm.trans last
      · change integral (finRotate (d+1) i).val - integral i.val = req i
        rw [coe_finRotate_of_ne_last hi, opened, add_sub_cancel_left]

open Function

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bit_onto : Surjective bit := by
  intro a
  fin_cases a <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

private theorem xor_edge (a b p q c : Bool) :
    Bool.xor (Bool.xor a p) (Bool.xor b q) = c ↔
      bit q - bit p = bit c + bit a + bit b := by
  revert a b p q c
  decide +kernel

private theorem xor_ne (a b : Bool) : Bool.xor a b = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

private theorem xor_eq (a b : Bool) : Bool.xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem xor_cancel_left (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by
  cases a <;> cases b <;> rfl

private theorem two_edge_eq {a b c : Bool} (ha : a ≠ c) (hb : c ≠ b) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

private def graphOfPairs {W : Type*} [DecidableEq W] (E : Finset (W × W)) : SimpleGraph W :=
  SimpleGraph.fromEdgeSet (↑(E.image fun p => s(p.1, p.2)) : Set (Sym2 W))

private theorem graphOfPairs_size {W : Type*} [DecidableEq W] (E : Finset (W × W)) :
    (graphOfPairs E).edgeSet.ncard ≤ E.card := by
  rw [graphOfPairs, SimpleGraph.edgeSet_fromEdgeSet]
  exact (Set.ncard_le_ncard Set.sdiff_subset (E.image _).finite_toSet).trans
    (by simpa only [Set.ncard_coe_finset] using
      (Finset.card_image_le (s := E) (f := fun p => s(p.1, p.2))))

private theorem graphOfPairs_color {W : Type*} [DecidableEq W] (E : Finset (W × W))
    (noLoops : ∀ e ∈ E, e.1 ≠ e.2) (f : W → Bool) :
    (∀ u v, (graphOfPairs E).Adj u v → f u ≠ f v) ↔ ∀ e ∈ E, f e.1 ≠ f e.2 := by
  constructor
  · intro h e he
    exact h e.1 e.2 ((SimpleGraph.fromEdgeSet_adj _).2
      ⟨Finset.mem_image_of_mem _ he, noLoops e he⟩)
  · intro h u v uv
    have mem : s(u, v) ∈ E.image (fun p => s(p.1, p.2)) :=
      ((SimpleGraph.fromEdgeSet_adj _).1 uv).1
    obtain ⟨e, he, huv⟩ := Finset.mem_image.mp mem
    rcases Sym2.eq_iff.mp huv with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · rw [← hu, ← hv]
      exact h e he
    · rw [← hu, ← hv]
      exact (h e he).symm

private def pathPairs {W : Type*} [DecidableEq W] {d : ℕ}
    (L R : Fin d → W) (pivot : Fin d) (middle : Option W) : Finset (W × W) :=
  match middle with
  | none => univ.image (fun i => (L i, R i))
  | some w => insert (L pivot, w) (insert (w, R pivot)
      ((univ.erase pivot).image (fun i => (L i, R i))))

private def charge {W : Type*} {d : ℕ} (pivot : Fin d) (middle : Option W) (i : Fin d) : Bool :=
  !(middle.isSome && decide (i = pivot))

private theorem pathPairs_bound {W : Type*} [DecidableEq W] {d : ℕ}
    (L R : Fin d → W) (pivot : Fin d) (middle : Option W) :
    (pathPairs L R pivot middle).card ≤ d + (if middle.isSome then 1 else 0) := by
  cases middle with
  | none =>
    simpa [pathPairs] using (Finset.card_image_le (s := (univ : Finset (Fin d)))
      (f := fun i => (L i, R i)))
  | some w =>
    let rest := (univ.erase pivot).image (fun i => (L i, R i))
    have hc : rest.card ≤ d - 1 :=
      (Finset.card_image_le).trans (by simp [Finset.card_erase_of_mem])
    have h1 := Finset.card_insert_le (w, R pivot) rest
    have h2 := Finset.card_insert_le (L pivot, w) (insert (w, R pivot) rest)
    change (insert (L pivot, w) (insert (w, R pivot) rest)).card ≤ d + 1
    calc
      _ ≤ (insert (w, R pivot) rest).card + 1 := h2
      _ ≤ rest.card + 1 + 1 := Nat.add_le_add_right h1 1
      _ ≤ d + 1 := by have hd := pivot.isLt; omega

private theorem path_coloring {W : Type*} [DecidableEq W] {d : ℕ}
    (L R : Fin d → W) (pivot : Fin d) (middle : Option W) (f : W → Bool) :
    (∀ e ∈ pathPairs L R pivot middle, f e.1 ≠ f e.2) ↔
      (∀ i, Bool.xor (f (L i)) (f (R i)) = charge pivot middle i) ∧
      (∀ w, middle = some w → f (L pivot) ≠ f w) := by
  cases middle with
  | none => simp [pathPairs, charge]
  | some w =>
    have constraints : (∀ e ∈ pathPairs L R pivot (some w), f e.1 ≠ f e.2) ↔
        (f (L pivot) ≠ f w ∧ f w ≠ f (R pivot)) ∧
        ∀ i, i ≠ pivot → f (L i) ≠ f (R i) := by
      simp [pathPairs, and_assoc]
    rw [constraints]
    constructor
    · rintro ⟨⟨ha, hb⟩, rest⟩
      refine ⟨fun i => ?_, fun z hz => by simpa using (Option.some.inj hz ▸ ha)⟩
      by_cases hi : i = pivot
      · subst i
        simpa [charge, xor_eq] using two_edge_eq ha hb
      · simpa [charge, hi, xor_ne] using rest i hi
    · rintro ⟨ends, mid⟩
      have ha := mid w rfl
      have hp : f (L pivot) = f (R pivot) := by simpa [charge, xor_eq] using ends pivot
      exact ⟨⟨ha, fun he => ha (hp.trans he.symm)⟩,
        fun i hi => by simpa [charge, hi, xor_ne] using ends i⟩

private theorem charge_sum {W : Type*} {d : ℕ} (pivot : Fin d) (middle : Option W) :
    (∑ i : Fin d, bit (charge pivot middle i)) =
      (↑(if middle.isSome then d - 1 else d) : ZMod 2) := by
  cases middle with
  | none => simp [charge, bit]
  | some w =>
    have h (i : Fin d) : bit (charge pivot (some w) i) =
        if i ≠ pivot then (1 : ZMod 2) else 0 := by
      by_cases hi : i = pivot <;> simp [charge, bit, hi]
    simp only [h, ← Finset.sum_filter, Option.isSome_some, ite_true]
    have erased : (univ.filter fun i : Fin d => i ≠ pivot) = univ.erase pivot := by ext i; simp
    rw [erased]
    simp [Finset.card_erase_of_mem]

private def FlipColor {n k h : ℕ} (g : Fin n → Fin k) (J : SimpleGraph (Fin n ⊕ Fin h))
    (x : Fin n → Bool) : Prop :=
  ∃ (flip : Fin k → Bool) (f : (Fin n ⊕ Fin h) → Bool),
    (∀ v, f (Sum.inl v) = Bool.xor (x v) (flip (g v))) ∧
    ∀ u v, J.Adj u v → f u ≠ f v

private theorem subdivided_cycle {n k h d : ℕ} (g : Fin n → Fin k)
    (group : Fin d → Fin k) (inj : Injective group) (left right : Fin d → Fin n)
    (gl : ∀ i, g (left i) = group i) (gr : ∀ i, g (right i) = group i)
    (apart : ∀ i j, left i ≠ right j) (pivot : Fin d) (middle : Option (Fin n ⊕ Fin h))
    (spare : ∀ v i, middle = some (.inl v) → g v ≠ group i) :
    ∃ J : SimpleGraph (Fin n ⊕ Fin h),
      J.edgeSet.ncard ≤ d + (if middle.isSome then 1 else 0) ∧ ∀ x,
      FlipColor g J x ↔
        (↑(if middle.isSome then d - 1 else d) : ZMod 2) +
          ∑ i, (bit (x (left i)) + bit (x (right i))) = 0 := by
  classical
  let L (i : Fin d) : Fin n ⊕ Fin h := .inl (left i)
  let R (i : Fin d) : Fin n ⊕ Fin h := .inl (right (finRotate d i))
  let E := pathPairs L R pivot middle
  have disjoint (i : Fin d) : L i ≠ R i := fun eq => apart _ _ (Sum.inl.inj eq)
  have noLoops : ∀ e ∈ E, e.1 ≠ e.2 := by
    cases hm : middle with
    | none => simp [E, pathPairs, hm, disjoint]
    | some w =>
      have wl : L pivot ≠ w := by
        intro eq
        exact (spare (left pivot) pivot (by simpa only [L, ← eq] using hm)) (gl pivot)
      have wr : w ≠ R pivot := by
        intro eq
        exact (spare (right (finRotate d pivot)) (finRotate d pivot) (by simpa only [R, eq] using hm)) (gr _)
      simp [E, pathPairs, hm, wl, wr, disjoint]
  refine ⟨graphOfPairs E, (graphOfPairs_size E).trans (pathPairs_bound L R pivot middle), ?_⟩
  intro x
  let req (i : Fin d) := bit (charge pivot middle i) + bit (x (left i)) +
    bit (x (right (finRotate d i)))
  have sumEq : (∑ i, req i) =
      (↑(if middle.isSome then d - 1 else d) : ZMod 2) +
        ∑ i, (bit (x (left i)) + bit (x (right i))) := by
    simp only [req, sum_add_distrib, charge_sum]
    rw [Equiv.sum_comp (finRotate d) (fun i => bit (x (right i))), add_assoc]
  rw [← sumEq, ← cycle_soluble req]
  have colors (f : (Fin n ⊕ Fin h) → Bool) :
      (∀ u v, (graphOfPairs E).Adj u v → f u ≠ f v) ↔
        (∀ i, Bool.xor (f (L i)) (f (R i)) = charge pivot middle i) ∧
        ∀ w, middle = some w → f (L pivot) ≠ f w :=
    (graphOfPairs_color E noLoops f).trans (path_coloring L R pivot middle f)
  constructor
  · rintro ⟨flip, f, terminals, adjacent⟩
    refine ⟨fun i => bit (flip (group i)), fun i => ?_⟩
    have he := ((colors f).mp adjacent).1 i
    change Bool.xor (f (.inl (left i))) (f (.inl (right (finRotate d i)))) = _ at he
    rw [terminals, terminals, gl, gr] at he
    exact (xor_edge _ _ _ _ _).mp he
  · rintro ⟨phase, equation⟩
    choose p hp using fun i => bit_onto (phase i)
    let baseFlip := Function.extend group p (fun _ => false)
    let leftColor := Bool.xor (x (left pivot)) (p pivot)
    let middleColor := !leftColor
    let flip (j : Fin k) := match middle with
      | some (.inl v) => if j = g v then Bool.xor (x v) middleColor else baseFlip j
      | _ => baseFlip j
    let f : (Fin n ⊕ Fin h) → Bool :=
      Sum.elim (fun v => Bool.xor (x v) (flip (g v))) (fun _ => middleColor)
    have activeFlip (i : Fin d) : flip (group i) = p i := by
      have hp' : baseFlip (group i) = p i := inj.extend_apply p (fun _ => false) i
      cases hm : middle with
      | none => simpa only [flip, hm] using hp'
      | some w =>
        cases w with
        | inl v => simpa only [flip, hm, ite_eq_right (spare v i hm).symm] using hp'
        | inr a => simpa only [flip, hm] using hp'
    have leftValue (i : Fin d) : f (L i) = Bool.xor (x (left i)) (p i) := by
      change Bool.xor (x (left i)) (flip (g (left i))) = _
      rw [gl, activeFlip]
    have rightValue (i : Fin d) : f (R i) =
        Bool.xor (x (right (finRotate d i))) (p (finRotate d i)) := by
      change Bool.xor (x (right (finRotate d i))) (flip (g (right (finRotate d i)))) = _
      rw [gr, activeFlip]
    refine ⟨flip, f, fun _ => rfl, (colors f).mpr ⟨fun i => ?_, fun w hm => ?_⟩⟩
    · rw [leftValue, rightValue]
      exact (xor_edge _ _ _ _ _).mpr (by simpa only [hp, req] using equation i)
    · have value : f w = middleColor := by
        cases w with
        | inl v =>
          change Bool.xor (x v) (flip (g v)) = middleColor
          simp only [flip, hm, ite_true, xor_cancel_left]
        | inr a => rfl
      rw [leftValue, value]
      change leftColor ≠ !leftColor
      cases leftColor <;> decide

private theorem bit_sum {V : Type*} (S : Finset V) (x : V → Bool)
    (decider : DecidablePred (fun v => x v = true)) :
    (∑ v ∈ S, bit (x v)) = ((@Finset.filter V (fun v => x v = true) decider S).card : ZMod 2) := by
  calc
    _ = ∑ v ∈ S, @ite (ZMod 2) (x v = true) (decider v) 1 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : x v = true <;> simp [bit, hv]
    _ = ∑ _ ∈ @Finset.filter V _ decider S, (1 : ZMod 2) :=
      (@Finset.sum_filter V (ZMod 2) S _ (fun v => x v = true) decider (fun _ => 1)).symm
    _ = _ := by simp

private theorem parity_eq (a c : ℕ) :
    ((a : ZMod 2) + (c : ZMod 2) = 0) ↔ c % 2 = a % 2 := by
  have neg_self : ∀ z : ZMod 2, -z = z := by decide +kernel
  rw [add_comm, add_eq_zero_iff_eq_neg, neg_self, ZMod.natCast_eq_natCast_iff']

private theorem previous_parity {s b : ℕ} (positive : 0 < s) (bound : b < 2)
    (different : s % 2 ≠ b) : (s - 1) % 2 = b := by
  omega

theorem sufficient : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n k : Nat, ∀ (g : Fin n → Fin k) (S : Finset (Fin n)) (b : Fin 2), S.Nonempty →
  let V := Fin n
  let active := Finset.univ.filter (fun i : Fin k => ∃ v ∈ S, g v = i)
  let s := active.card
  let extra := if s % 2 = b.val then 0 else 1
  let yes := fun {h : Nat} (J : SimpleGraph (V ⊕ Fin h)) (x : V → Bool) =>
    ∃ (flip : Fin k → Bool) (f : (V ⊕ Fin h) → Bool),
      (∀ v : V, f (Sum.inl v) = Bool.xor (x v) (flip (g v))) ∧
      ∀ u v, J.Adj u v → f u ≠ f v
  ∀ h m : Nat,
    ((∀ i ∈ active, (S.filter (fun v => g v = i)).card = 2) ∧
      s + extra ≤ m ∧ (extra = 0 ∨ 0 < h ∨ ∃ v : V, g v ∉ active)) →
    ∃ J : SimpleGraph (V ⊕ Fin h), J.edgeSet.ncard ≤ m ∧
      ∀ x : V → Bool, yes J x ↔ (S.filter (fun v => x v = true)).card % 2 = b.val) := by
  classical
  intro n k g S b nonempty
  dsimp only
  intro h m conditions
  let _ : ∀ P : Prop, Decidable P := Classical.propDecidable
  let active := Finset.univ.filter (fun i : Fin k => ∃ v ∈ S, g v = i)
  let s := active.card
  let extra := if s % 2 = b.val then 0 else 1
  change ((∀ i ∈ active, (S.filter (fun v => g v = i)).card = 2) ∧
    s + extra ≤ m ∧ (extra = 0 ∨ 0 < h ∨ ∃ v : Fin n, g v ∉ active)) at conditions
  obtain ⟨counts, budget, available⟩ := conditions
  change ∃ J : SimpleGraph (Fin n ⊕ Fin h), J.edgeSet.ncard ≤ m ∧
    ∀ x, FlipColor g J x ↔ (S.filter (fun v => x v = true)).card % 2 = b.val
  have in_active (v : Fin n) (hv : v ∈ S) : g v ∈ active :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hv, rfl⟩⟩
  have positive : 0 < s := by
    obtain ⟨v, hv⟩ := nonempty
    exact Finset.card_pos.mpr ⟨g v, in_active v hv⟩
  let pivot : Fin s := ⟨0, positive⟩
  let idx : Fin s ≃ active := active.equivFin.symm
  let group (i : Fin s) : Fin k := (idx i).val
  have group_in (i : Fin s) : group i ∈ active := (idx i).property
  have inj : Injective group := fun _ _ he => idx.injective (Subtype.ext he)
  choose left right distinct pair using fun i : Fin s =>
    Finset.card_eq_two.mp (counts (group i) (group_in i))
  have gl (i : Fin s) : g (left i) = group i := by
    have hv : left i ∈ S.filter (fun v => g v = group i) := by rw [pair i]; simp
    exact (Finset.mem_filter.mp hv).2
  have gr (i : Fin s) : g (right i) = group i := by
    have hv : right i ∈ S.filter (fun v => g v = group i) := by rw [pair i]; simp
    exact (Finset.mem_filter.mp hv).2
  have apart (i j : Fin s) : left i ≠ right j := by
    intro eq
    have same : i = j := inj ((gl i).symm.trans ((congrArg g eq).trans (gr j)))
    subst j
    exact distinct i eq
  have pair_sum (x : Fin n → Bool) : (∑ i, (bit (x (left i)) + bit (x (right i)))) =
      ((S.filter (fun v => x v = true)).card : ZMod 2) := by
    calc
      _ = ∑ i : Fin s, ∑ v ∈ S.filter (fun v => g v = group i), bit (x v) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [pair i, Finset.sum_insert (by simpa using distinct i), Finset.sum_singleton]
      _ = ∑ i : active, ∑ v ∈ S.filter (fun v => g v = i.val), bit (x v) :=
        Equiv.sum_comp idx (fun i : active => ∑ v ∈ S.filter (fun v => g v = i.val), bit (x v))
      _ = ∑ i ∈ active, ∑ v ∈ S.filter (fun v => g v = i), bit (x v) :=
        Finset.sum_coe_sort active (fun i : Fin k => ∑ v ∈ S.filter (fun v => g v = i), bit (x v))
      _ = ∑ v ∈ S, bit (x v) := Finset.sum_fiberwise_of_maps_to in_active _
      _ = _ := bit_sum S x (fun _ => Classical.propDecidable _)
  have middle_exists : ∃ middle : Option (Fin n ⊕ Fin h),
      middle.isSome = decide (s % 2 ≠ b.val) ∧
      ∀ v, middle = some (.inl v) → g v ∉ active := by
    by_cases parity : s % 2 = b.val
    · exact ⟨none, by simp [parity], by simp⟩
    · rcases available with zero | spareAux | ⟨v, spareTerminal⟩
      · simp [extra, parity] at zero
      · exact ⟨some (.inr ⟨0, spareAux⟩), by simp [parity], by simp⟩
      · refine ⟨some (.inl v), by simp [parity], ?_⟩
        intro w eq
        have e : v = w := Sum.inl.inj (Option.some.inj eq)
        exact e ▸ spareTerminal
  obtain ⟨middle, middleFlag, spare⟩ := middle_exists
  obtain ⟨J, edges, colors⟩ := subdivided_cycle g group inj left right gl gr apart pivot middle
    (fun v i hv hi => spare v hv (hi.symm ▸ group_in i))
  by_cases parity : s % 2 = b.val
  · have missing : middle.isSome = false := by simpa [parity] using middleFlag
    have edge_le : J.edgeSet.ncard ≤ s := by simpa [missing] using edges
    have fits : s ≤ m := by simpa [extra, parity] using budget
    refine ⟨J, edge_le.trans fits, fun x => ?_⟩
    rw [colors, pair_sum, parity_eq]
    simp [missing, parity]
  · have present : middle.isSome = true := by simpa [parity] using middleFlag
    have edge_le : J.edgeSet.ncard ≤ s + 1 := by simpa [present] using edges
    have fits : s + 1 ≤ m := by simpa [extra, parity] using budget
    refine ⟨J, edge_le.trans fits, fun x => ?_⟩
    rw [colors, pair_sum, parity_eq]
    simp [present, previous_parity positive b.isLt parity]

end Block3201Sufficient

end

end PEqualNP.Outside.L_lib_3201_aux

open PEqualNP.Outside.L_lib_3201_aux in
theorem PEqualNP.Outside.L_lib_3201 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n k : Nat, ∀ (g : Fin n → Fin k) (S : Finset (Fin n)) (b : Fin 2), S.Nonempty →
  let V := Fin n
  let active := Finset.univ.filter (fun i : Fin k => ∃ v ∈ S, g v = i)
  let s := active.card
  let extra := if s % 2 = b.val then 0 else 1
  let yes := fun {h : Nat} (J : SimpleGraph (V ⊕ Fin h)) (x : V → Bool) =>
    ∃ (flip : Fin k → Bool) (f : (V ⊕ Fin h) → Bool),
      (∀ v : V, f (Sum.inl v) = Bool.xor (x v) (flip (g v))) ∧
      ∀ u v, J.Adj u v → f u ≠ f v
  ∀ h m : Nat,
    (∃ J : SimpleGraph (V ⊕ Fin h), J.edgeSet.ncard ≤ m ∧
      ∀ x : V → Bool, yes J x ↔ (S.filter (fun v => x v = true)).card % 2 = b.val) ↔
    (∀ i ∈ active, (S.filter (fun v => g v = i)).card = 2) ∧
      s + extra ≤ m ∧ (extra = 0 ∨ 0 < h ∨ ∃ v : V, g v ∉ active)) := by
  intro n k g S b nonempty
  dsimp only
  intro h m
  exact ⟨L3201.necessary n k g S b nonempty h m,
    Block3201Sufficient.sufficient n k g S b nonempty h m⟩
