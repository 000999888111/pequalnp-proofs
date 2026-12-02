import PEqualNP.Defs
import Mathlib

-- Prefix-bound lift ported from 8df3f1e739e69258fd0ae5f3dc57f6d4db4fd88d,
-- lean/PEqualNP/Outside/L_pcx_617.lean; only namespace qualifiers adapted.


namespace PEqualNP.Outside.L_pcx_618.Lift.Flat
variable {k m : ℕ}
def n (k m s : ℕ) := k+m*(s-1)
def vertex (src dst : Fin m → Fin k) (s : ℕ) (e : Fin m) (t : ℕ) :=
  if t=0 then (src e).val else if t=s then (dst e).val else k+e.val*(s-1)+(t-1)
def proper (src dst : Fin m → Fin k) (s : ℕ) (g : ℕ → Fin 3) :=
  ∀ e t, t < s → g (vertex src dst s e t) ≠ g (vertex src dst s e (t+1))
def inside (k s e t : ℕ) := k+e*(s-1)+(t-1)
lemma vertex_zero (src dst : Fin m → Fin k) (s : ℕ) (e : Fin m) : vertex src dst s e 0=(src e).val := by simp [vertex]
lemma vertex_end (src dst : Fin m → Fin k) (s : ℕ) (hs : 0 < s) (e : Fin m) : vertex src dst s e s=(dst e).val := by simp [vertex,Nat.ne_of_gt hs]
lemma vertex_inside (src dst : Fin m → Fin k) (s : ℕ) (e : Fin m) (t : ℕ) (h : 0 < t) (ht : t < s) : vertex src dst s e t=inside k s e.val t := by simp [vertex,inside,Nat.ne_of_gt h,Nat.ne_of_lt ht]
lemma inside_ge (k s e t : ℕ) : k ≤ inside k s e t  := by unfold inside;omega
lemma inside_lt {s t : ℕ} (e : Fin m) (ht : 0 < t) (hs : t < s) : inside k s e.val t < n k m s := by
  have h := Nat.mul_le_mul_right (s-1) (show e.val+1 ≤ m from e.isLt)
  rw [Nat.add_mul] at h
  simp only [one_mul] at h
  unfold inside n
  omega
lemma inside_owner {s t : ℕ} (e : Fin m) (ht : 0 < t) (hs : t < s) :
    (inside k s e.val t-k)/(s-1)=e.val := by
  have h : 0 < s-1 := by omega
  have q : t-1 < s-1 := by omega
  have id : inside k s e.val t-k = (t-1)+e.val*(s-1) := by unfold inside;omega
  rw [id,Nat.add_mul_div_right _ _ h, Nat.div_eq_of_lt q, Nat.zero_add]
lemma inside_pos {s t : ℕ} (e : Fin m) (ht : 0 < t) (hs : t < s) :
    (inside k s e.val t-k) % (s-1)+1=t := by
  have id : inside k s e.val t-k = (t-1)+e.val*(s-1) := by unfold inside;omega
  rw [id,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega)]
  omega
lemma vertex_lt (src dst : Fin m → Fin k) (s : ℕ) (e : Fin m) (t : ℕ) (ht : t ≤ s) :
    vertex src dst s e t < n k m s := by
  by_cases a : t=0
  · subst t;rw [vertex_zero];have := (src e).isLt;unfold n;omega
  by_cases b : t=s
  · subst t;rw [vertex_end _ _ _ (by omega)];have := (dst e).isLt;unfold n;omega
  rw [vertex_inside _ _ _ _ _ (by omega) (by omega)]
  exact inside_lt e (by omega) (by omega)
lemma vertex_ne (src dst : Fin m → Fin k) (s : ℕ) (hn : ∀ e,src e ≠ dst e) (e : Fin m)
    (t : ℕ) (ht : t < s) : vertex src dst s e t ≠ vertex src dst s e (t+1) := by
  by_cases a : t=0
  · subst t;rw [vertex_zero]
    by_cases b : s=1
    · subst s;rw [vertex_end _ _ _ (by omega)];exact fun h => hn e (Fin.ext h)
    · rw [vertex_inside _ _ _ _ _ (by omega) (by omega)];exact ne_of_lt (lt_of_lt_of_le (src e).isLt (inside_ge k s e.val (0+1)))
  rw [vertex_inside _ _ _ _ _ (by omega) ht]
  by_cases b : t+1=s
  · rw [b,vertex_end _ _ _ (by omega)];have := (dst e).isLt;have := inside_ge k s e.val t;omega
  rw [vertex_inside _ _ _ _ _ (by omega) (by omega)]
  unfold inside
  omega

def sign (b : Bool) : ℤ := if b then 1 else -1
def disp (u : List (ℕ×Bool)) (a : ℕ) : ℤ := (u.map (fun z => if z.1=a then sign z.2 else 0)).sum
def step (x : ℕ → ℤ) (z : ℕ×Bool) (a : ℕ) := x a + if z.1=a then sign z.2 else 0
lemma disp_append (u v : List (ℕ×Bool)) (a : ℕ) : disp (u++v) a=disp u a+disp v a := by simp [disp]
lemma disp_nil (a : ℕ) : disp [] a=0 := by simp [disp]
lemma disp_one (z : ℕ×Bool) (a : ℕ) : disp [z] a=if z.1=a then sign z.2 else 0 := by simp [disp]
def tone (h : ℤ) := Fin.ofNat 3 (h % 3).toNat
lemma tone_spec (h : ℤ) : ((tone h).val:ℤ)=h % 3 := by
  change (((h % 3).toNat % 3:ℕ):ℤ)=_
  omega
lemma tone_eq_iff (a b : ℤ) : tone a=tone b ↔ a % 3=b % 3 := by
  constructor
  · intro h;rw [←tone_spec,←tone_spec b,h]
  · intro h;apply Fin.ext;have := tone_spec a;have := tone_spec b;omega
lemma tone_shift (a b : ℤ) (h : a % 3=b % 3) (z : ℤ) : tone (a+2*z)=tone (b+2*z) := by
  rw [tone_eq_iff];omega
lemma tone_proper {a b : ℤ} (h : |a-b|=1) : tone a ≠ tone b := by
  intro eq;have mo := (tone_eq_iff _ _).mp eq;rw [abs_eq (by decide : (0:ℤ) ≤ 1)] at h;omega
end PEqualNP.Outside.L_pcx_618.Lift.Flat

namespace PEqualNP.Outside.L_pcx_618.Lift.Seed
open Flat
variable {k m : ℕ}
def forward (a b : Fin 3) : Bool := b.val == (a.val+1) % 3
def rise (a b : Fin 3) : ℤ := if forward a b then 1 else -1
lemma rise_unit (a b : Fin 3) : rise a b=1 ∨ rise a b= -1 := by unfold rise;split <;> simp
lemma rise_color (a b : Fin 3) (hab : a ≠ b) (h : ℤ) (hh : h % 3=(a.val:ℤ)) :
    (h+rise a b) % 3=(b.val:ℤ) := by
  have ne : a.val ≠ b.val := fun e => hab (Fin.ext e)
  have := a.isLt;have := b.isLt
  unfold rise forward
  split <;> rename_i eq <;> simp only [beq_iff_eq] at eq <;> omega

def heights (g : ℕ → Fin 3) (v : Fin m → ℕ → ℕ) (e : Fin m) : ℕ → ℤ
  | 0 => (g (v e 0)).val
  | t+1 => heights g v e t + rise (g (v e t)) (g (v e (t+1)))

def unit (s : ℕ) (H : Fin m → ℕ → ℤ) := ∀ e t, t < s → |H e (t+1)-H e t|=1
def view (v : Fin m → ℕ → ℕ) (H : Fin m → ℕ → ℤ) (x : ℕ → ℤ) (e : Fin m) (t : ℕ) := H e t+2*x (v e t)
lemma initial_unit (s : ℕ) (g : ℕ → Fin 3) (v : Fin m → ℕ → ℕ) : unit s (heights g v) := by
  intro e t ht
  rw [heights,add_sub_cancel_left,abs_eq (by decide : (0:ℤ) ≤ 1)]
  exact rise_unit _ _
lemma residue (s : ℕ) (g : ℕ → Fin 3) (v : Fin m → ℕ → ℕ)
    (ok : ∀ e t, t < s → g (v e t) ≠ g (v e (t+1))) (e : Fin m) (t : ℕ) (ht : t ≤ s) :
    heights g v e t % 3=((g (v e t)).val:ℤ) := by
  induction t with
  | zero => change ((g (v e 0)).val:ℤ) % 3=_;exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (g (v e 0)).isLt)
  | succ t ih => exact rise_color _ _ (ok e t (by omega)) _ (ih (by omega))
lemma height_count (g : ℕ → Fin 3) (v : Fin m → ℕ → ℕ) (e : Fin m) (t : ℕ) :
    heights g v e t-heights g v e 0 = 2*(((List.range t).countP (fun i=>forward (g (v e i)) (g (v e (i+1))))):ℤ)-(t:ℤ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show heights g v e (t+1)=heights g v e t+rise (g (v e t)) (g (v e (t+1))) from rfl,List.range_succ,List.countP_append]
    cases h : forward (g (v e t)) (g (v e (t+1))) <;> simp [rise,h] at ih ⊢ <;> omega
lemma span {s : ℕ} {H : Fin m → ℕ → ℤ} (u : unit s H) (e : Fin m) (t : ℕ) (ht : t ≤ s) :
    |H e t-H e 0| ≤ (t:ℤ) := by
  rw [abs_le]
  induction t with
  | zero => simp
  | succ t ih =>
    have old := ih (by omega)
    have next := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp (u e t (by omega))
    push_cast;omega

lemma preserve_unit {v : Fin m → ℕ → ℕ} {s : ℕ} (distinct : ∀ e t,t < s → v e t ≠ v e (t+1))
    {H : Fin m → ℕ → ℤ} {x : ℕ → ℤ} (ok : unit s (view v H x)) (z : ℕ×Bool)
    (ne : ∀ e t,t < s → tone (view v H (step x z) e t) ≠ tone (view v H (step x z) e (t+1))) :
    unit s (view v H (step x z)) := by
  intro e t ht
  have old := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp (ok e t ht)
  have diff := (tone_eq_iff _ _).not.mp (ne e t ht)
  have d := distinct e t ht
  unfold view step at *
  rw [abs_eq (by decide : (0:ℤ) ≤ 1)]
  rcases z with ⟨a,b⟩
  cases b <;> by_cases he : a=v e t <;> by_cases ho : a=v e (t+1) <;> simp_all [sign] <;> omega

lemma all_prefix {v : Fin m → ℕ → ℕ} {s : ℕ} (distinct : ∀ e t,t < s → v e t ≠ v e (t+1))
    (g : ℕ → Fin 3) (go : ∀ e t,t < s → g (v e t) ≠ g (v e (t+1))) (u : List (ℕ×Bool))
    (legal : ∀ j ≤ u.length, ∀ e t,t < s → tone (((g (v e t)).val:ℤ)+2*disp (u.take j) (v e t)) ≠ 
      tone (((g (v e (t+1))).val:ℤ)+2*disp (u.take j) (v e (t+1)))) (j : ℕ) (hj : j ≤ u.length) :
    unit s (view v (heights g v) (disp (u.take j))) := by
  induction j with
  | zero => simpa [unit,view,disp] using initial_unit s g v
  | succ j ih =>
    have hj' : j < u.length := by omega
    have upd : disp (u.take (j+1))=step (disp (u.take j)) u[j] := by
      funext a;rw [List.take_succ_eq_append_getElem hj',disp_append,disp_one];rfl
    rw [upd]
    apply preserve_unit distinct (ih (by omega))
    intro e t ht
    rw [←upd]
    unfold view
    have cc (i : ℕ) (hi : i ≤ s) : tone (heights g v e i+2*disp (u.take (j+1)) (v e i))=
        tone (((g (v e i)).val:ℤ)+2*disp (u.take (j+1)) (v e i)) := by
      apply tone_shift
      rw [residue s g v go e i hi,Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (g (v e i)).isLt)]
    rw [cc t (by omega),cc (t+1) (by omega)]
    exact legal _ hj e t ht
end PEqualNP.Outside.L_pcx_618.Lift.Seed

namespace PEqualNP.Outside.L_pcx_618.Lift.Order
open Flat Seed
lemma arrange (rel : ℕ → ℕ → Prop) (rank : ℕ → ℕ) (S : Finset ℕ)
    (dep : ∀ a ∈ S, ∀ b, rel b a → b ∈ S ∧ rank b < rank a) :
    ∃ vs : List ℕ, vs.toFinset=S ∧ vs.Nodup ∧
      ∀ j, ∀ a ∈ vs.take j, ∀ b, rel b a → b ∈ vs.take j := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases empty : S=∅
    · subst S;exact ⟨[],by simp,by simp,by simp⟩
    obtain ⟨z,hz,maximal⟩ := Finset.exists_max_image S rank (Finset.nonempty_iff_ne_empty.mpr empty)
    let T := S.erase z
    have sub : T ⊂ S := Finset.erase_ssubset hz
    have small : ∀ a ∈ T, ∀ b, rel b a → b ∈ T ∧ rank b < rank a := by
      intro a ha b hb
      have eq := Finset.mem_erase.mp ha
      obtain ⟨mem,lt⟩ := dep a eq.2 b hb
      have cap := maximal a eq.2
      exact ⟨Finset.mem_erase.mpr ⟨fun h=>by subst b;omega,mem⟩,lt⟩
    obtain ⟨ws,ww,nd,pre⟩ := ih T sub small
    have missed : z ∉ ws := by intro h;have hz' := List.mem_toFinset.mpr h;rw [ww] at hz';exact (Finset.mem_erase.mp hz').1 rfl
    have all : (ws++[z]).toFinset=S := by simp [ww,T,Finset.insert_erase hz]
    have ndlast : (ws++[z]).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨nd,by simp,?_⟩
      intro a ha b hb eq
      have bz := List.mem_singleton.mp hb
      exact missed (by simpa only [eq,bz] using ha)
    refine ⟨ws++[z],all,ndlast,?_⟩
    intro j a ha b hb
    by_cases short : j ≤ ws.length
    · simpa only [List.take_append_of_le_length short] using pre j a (by simpa only [List.take_append_of_le_length short] using ha) b hb
    · have len : (ws++[z]).length ≤ j := by simp;omega
      rw [List.take_of_length_le len] at ha ⊢
      apply List.mem_toFinset.mp
      rw [all]
      apply (dep a ?_ b hb).1
      rw [←all];exact List.mem_toFinset.mpr ha

def lower {m : ℕ} (s : ℕ) (v : Fin m → ℕ → ℕ) (F : Fin m → ℕ → ℤ) (a b : ℕ) :=
  ∃ e t, t < s ∧ ((v e t=a ∧ v e (t+1)=b ∧ F e t < F e (t+1)) ∨
    (v e (t+1)=a ∧ v e t=b ∧ F e (t+1) < F e t))

lemma shifted_unit {m s : ℕ} {v : Fin m → ℕ → ℕ} {F : Fin m → ℕ → ℤ} (uf : unit s F)
    (S : Finset ℕ) (down : ∀ a ∈ S,∀ b,lower s v F b a → b ∈ S) :
    unit s (fun e t=>F e t+if v e t ∈ S then 2 else 0) := by
  intro e t ht
  have d := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp (uf e t ht)
  rw [abs_eq (by decide : (0:ℤ) ≤ 1)]
  by_cases a : v e t ∈ S <;> by_cases b : v e (t+1) ∈ S <;> simp only [a,b,ite_true,ite_false]
  all_goals first | omega | skip
  · have h : ¬ F e (t+1) < F e t := fun lt => b (down _ a _ ⟨e,t,ht,Or.inr ⟨rfl,rfl,lt⟩⟩);omega
  · have h : ¬ F e t < F e (t+1) := fun lt => a (down _ b _ ⟨e,t,ht,Or.inl ⟨rfl,rfl,lt⟩⟩);omega

lemma disp_uniform (vs : List ℕ) (b : Bool) (a : ℕ) (nd : vs.Nodup) :
    disp (vs.map (fun v=>(v,b))) a=if a ∈ vs then sign b else 0 := by
  induction vs with
  | nil => simp [disp]
  | cons v vs ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp nd
    change (if v=a then sign b else 0)+disp (vs.map (fun x=>(x,b))) a = if a ∈ v::vs then sign b else 0
    rw [ih hs]
    by_cases h : v=a
    · subst v;simp [hn]
    · simp [h,Ne.symm h]

lemma orientation (b : Bool) (x y : ℤ) : (sign b)*((sign b)*x)=x ∧
    |sign b*x-sign b*y|=|x-y| := by
  cases b
  · change (-1:ℤ)*(-1*x)=x ∧ |(-1:ℤ)*x-(-1)*y|=|x-y|
    constructor
    · ring
    · rw [show (-1:ℤ)*x-(-1)*y= -(x-y) by ring,abs_neg]
  · change (1:ℤ)*(1*x)=x ∧ |(1:ℤ)*x-1*y|=|x-y|
    simp

end PEqualNP.Outside.L_pcx_618.Lift.Order

namespace PEqualNP.Outside.L_pcx_618.Lift.Region
open Flat Seed Order
variable {k m : ℕ} (src dst : Fin m → Fin k) (s : ℕ) (c : Fin k)
def incident (e : Fin m) := src e=c ∨ dst e=c
instance (e : Fin m) : Decidable (incident src dst c e) := inferInstanceAs (Decidable (_ ∨ _))
def depth (e : Fin m) (t : ℕ) := if src e=c then t else s-t
def rootHeight (F : Fin m → ℕ → ℤ) (e : Fin m) := if src e=c then F e 0 else F e s
def hit (F : Fin m → ℕ → ℤ) (e : Fin m) (t : ℕ) := incident src dst c e ∧ F e t=rootHeight src s c F e-(depth src s c e t:ℤ)
instance (F : Fin m → ℕ → ℤ) (e : Fin m) (t : ℕ) : Decidable (hit src dst s c F e t) := inferInstanceAs (Decidable (_ ∧ _))
def pairs := (Finset.univ.filter (incident src dst c)).product (Finset.range (s-1))
def support (F : Fin m → ℕ → ℤ) := insert c.val (((pairs src dst s c).filter (fun a=>hit src dst s c F a.1 (a.2+1))).image (fun a => inside k s a.1.val (a.2+1)))

def priority (a : ℕ) := if a < k then s else
  if h : (a-k)/(s-1) < m then s-depth src s c ⟨_,h⟩ ((a-k) % (s-1)+1) else 0
lemma priority_interior (e : Fin m) (t : ℕ) (ht : 0 < t) (hts : t < s) :
    priority src s c (inside k s e.val t)=s-depth src s c e t := by
  have ge := inside_ge k s e.val t
  simp only [priority,if_neg (by omega : ¬ inside k s e.val t < k),inside_owner e ht hts,inside_pos e ht hts,dif_pos e.isLt]
lemma mem_term (F : Fin m → ℕ → ℤ) (z : Fin k) : z.val ∈ support src dst s c F ↔ z=c := by
  classical
  simp only [support,Finset.mem_insert,Finset.mem_image]
  constructor
  · rintro (eq | ⟨a,ha,eq⟩)
    · exact Fin.ext eq
    · have h := inside_ge k s a.1.val (a.2+1);have := z.isLt;omega
  · rintro rfl;exact Or.inl rfl
lemma mem_inside (F : Fin m → ℕ → ℤ) (e : Fin m) (t : ℕ) (ht : 0 < t) (hts : t < s) :
    inside k s e.val t ∈ support src dst s c F ↔ hit src dst s c F e t := by
  classical
  simp only [support,Finset.mem_insert,Finset.mem_image]
  constructor
  · rintro (eq | ⟨⟨f,j⟩,mem,eq⟩)
    · have := inside_ge k s e.val t;have := c.isLt;omega
    · have details := Finset.mem_filter.mp mem
      have time := Finset.mem_range.mp (Finset.mem_product.mp details.1).2
      have jlt : j+1 < s := by omega
      have ed := congrArg (fun a=>(a-k)/(s-1)) eq
      have ti := congrArg (fun a=>(a-k) % (s-1)+1) eq
      change _ = _ at ed ti
      simp only [inside_owner f (by omega : 0 < j+1) jlt,inside_owner e ht hts] at ed
      simp only [inside_pos f (by omega : 0 < j+1) jlt,inside_pos e ht hts] at ti
      have hfe : f=e := Fin.ext ed
      simpa only [hfe,ti] using details.2
  · intro h
    right
    refine ⟨(e,t-1),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩,Finset.mem_range.mpr (by omega)⟩,?_⟩,?_⟩ <;> simpa only [show t-1+1=t by omega] using (by first | exact h | rfl)
lemma cap (F : Fin m → ℕ → ℤ) : (support src dst s c F).card ≤ 1+
    (List.finRange m).countP (fun e => src e==c || dst e==c)*(s-1) := by
  classical
  let E := Finset.univ.filter (incident src dst c)
  have count : E.card=(List.finRange m).countP (fun e=>src e==c || dst e==c) := by
    rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    congr 1;ext e;simp [E,incident]
  have small := Finset.card_image_le (s:=((pairs src dst s c).filter (fun a=>hit src dst s c F a.1 (a.2+1)))) (f:=fun a=>inside k s a.1.val (a.2+1))
  have cap := (Finset.card_filter_le (pairs src dst s c) (fun a=>hit src dst s c F a.1 (a.2+1)))
  have card : (pairs src dst s c).card=E.card*(s-1) := by simp [pairs,E]
  rw [count] at card
  unfold support
  have bound := Finset.card_insert_le c.val (((pairs src dst s c).filter (fun a=>hit src dst s c F a.1 (a.2+1))).image (fun a=>inside k s a.1.val (a.2+1)))
  omega
lemma within (F : Fin m → ℕ → ℤ) {a : ℕ} (ha : a ∈ support src dst s c F) : a < n k m s := by
  rcases Finset.mem_insert.mp ha with eq | ha
  · subst a;have := c.isLt;unfold n;omega
  · obtain ⟨⟨e,j⟩,mem,rfl⟩ := Finset.mem_image.mp ha
    have hj := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp mem).1).2
    exact inside_lt e (by omega) (by omega)

def slack (F : Fin m → ℕ → ℤ) := ∀ e, (src e=c → F e 0-(s:ℤ) < F e s) ∧ (dst e=c → F e s-(s:ℤ) < F e 0)
lemma endpoints (F : Fin m → ℕ → ℤ) (hs : 0 < s) (hn : ∀ e,src e ≠ dst e) (hf : slack src dst s c F) (e : Fin m) :
    (hit src dst s c F e 0 ↔ src e=c) ∧ (hit src dst s c F e s ↔ dst e=c) := by
  have l := (hf e).1;have r := (hf e).2;have ne := hn e
  by_cases a : src e=c <;> by_cases b : dst e=c <;> simp_all [hit,incident,depth,rootHeight] <;> omega
lemma support_spec (F : Fin m → ℕ → ℤ) (hs : 0 < s) (hn : ∀ e,src e ≠ dst e) (hf : slack src dst s c F) (e : Fin m) (t : ℕ) (ht : t ≤ s) :
    vertex src dst s e t ∈ support src dst s c F ↔ hit src dst s c F e t := by
  by_cases a : t=0
  · subst t;rw [vertex_zero,mem_term,(endpoints src dst s c F hs hn hf e).1]
  by_cases b : t=s
  · subst t;rw [vertex_end _ _ _ hs,mem_term,(endpoints src dst s c F hs hn hf e).2]
  rw [vertex_inside _ _ _ _ _ (by omega) (by omega),mem_inside _ _ _ _ _ _ _ (by omega) (by omega)]
lemma priority_spec (F : Fin m → ℕ → ℤ) (hs : 0 < s) (hn : ∀ e,src e ≠ dst e) (hf : slack src dst s c F) (e : Fin m) (t : ℕ) (ht : t ≤ s) (hit' : hit src dst s c F e t) :
    priority src s c (vertex src dst s e t)=s-depth src s c e t := by
  by_cases a : t=0
  · subst t;have h := ((endpoints src dst s c F hs hn hf e).1).mp hit';simp [vertex_zero,priority,(src e).isLt,depth,h,c.isLt]
  by_cases b : t=s
  · subst t;have h := ((endpoints src dst s c F hs hn hf e).2).mp hit';have ne : src e ≠ c := h ▸ hn e
    simp [vertex_end,hs,priority,(dst e).isLt,depth,ne]
  rw [vertex_inside _ _ _ _ _ (by omega) (by omega),priority_interior src s c e t (by omega) (by omega)]
lemma between (F : Fin m → ℕ → ℤ) (uf : unit s F) (e : Fin m) (i d : ℕ) (hd : i+d ≤ s) :
    |F e (i+d)-F e i| ≤ (d:ℤ) := by
  rw [abs_le]
  induction d with
  | zero => simp
  | succ d ih =>
    have old := ih (by omega)
    have next := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp (uf e (i+d) (by omega))
    change -((d:ℤ)+1) ≤ F e (i+d+1)-F e i ∧ F e (i+d+1)-F e i ≤ (d:ℤ)+1
    omega
lemma cone (F : Fin m → ℕ → ℤ) (uf : unit s F) (e : Fin m) (t : ℕ) (ht : t ≤ s) :
    rootHeight src s c F e-(depth src s c e t:ℤ) ≤ F e t := by
  by_cases a : src e=c
  · have h := (abs_le.mp (span uf e t ht)).1
    simp only [rootHeight,depth,a,ite_true];omega
  · have h := (abs_le.mp (between s F uf e t (s-t) (by omega))).2
    rw [show t+(s-t)=s by omega] at h
    simp only [rootHeight,depth,a,ite_false];omega
lemma down_step (F : Fin m → ℕ → ℤ) (uf : unit s F) (e : Fin m) (i j : ℕ) (hi : i ≤ s) (hj : j ≤ s)
    (adj : i+1=j ∨ j+1=i) (lower' : F e j < F e i) (h : hit src dst s c F e i) :
    hit src dst s c F e j ∧ s-depth src s c e j < s-depth src s c e i := by
  have d : F e i-F e j=1 := by
    rcases adj with rfl|rfl
    · have h := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp (uf e i (by omega));omega
    · have h := (abs_eq (by decide : (0:ℤ) ≤ 1)).mp (uf e j (by omega));omega
  have bound := cone src s c F uf e j hj
  obtain ⟨inc,eq⟩ := h
  have lim : depth src s c e j ≤ depth src s c e i+1 ∧ depth src s c e j ≤ s := by
    by_cases a : src e=c <;> simp [depth,a] <;> omega
  exact ⟨⟨inc,by omega⟩,by omega⟩
lemma down (F : Fin m → ℕ → ℤ) (uf : unit s F) (hs : 0 < s) (hn : ∀ e,src e ≠ dst e) (hf : slack src dst s c F) :
    ∀ a ∈ support src dst s c F, ∀ b, lower s (vertex src dst s) F b a → 
      b ∈ support src dst s c F ∧ priority src s c b < priority src s c a := by
  intro a ha b hb
  obtain ⟨e,t,ht,h|h⟩ := hb
  · obtain ⟨rfl,rfl,lt⟩ := h
    have hi := (support_spec src dst s c F hs hn hf e (t+1) (by omega)).mp ha
    obtain ⟨hj,less⟩ := down_step src dst s c F uf e (t+1) t (by omega) (by omega) (Or.inr rfl) lt hi
    exact ⟨(support_spec src dst s c F hs hn hf e t (by omega)).mpr hj,by simpa only [priority_spec src dst s c F hs hn hf e _ (by omega) hi,priority_spec src dst s c F hs hn hf e _ (by omega) hj] using less⟩
  · obtain ⟨rfl,rfl,lt⟩ := h
    have hi := (support_spec src dst s c F hs hn hf e t (by omega)).mp ha
    obtain ⟨hj,less⟩ := down_step src dst s c F uf e t (t+1) (by omega) (by omega) (Or.inl rfl) lt hi
    exact ⟨(support_spec src dst s c F hs hn hf e (t+1) (by omega)).mpr hj,by simpa only [priority_spec src dst s c F hs hn hf e _ (by omega) hi,priority_spec src dst s c F hs hn hf e _ (by omega) hj] using less⟩
end PEqualNP.Outside.L_pcx_618.Lift.Region

namespace PEqualNP.Outside.L_pcx_618.Lift.Move
open Flat Seed Order Region
variable {k m : ℕ}
lemma filtered_single (vs : List ℕ) (nd : vs.Nodup) (c : Fin k)
    (hit : c.val ∈ vs) (uniq : ∀ a ∈ vs, a < k → a=c.val) : vs.filter (fun a=>a < k)=[c.val] := by
  have nd' := nd.filter (fun a=>decide (a < k))
  have here : c.val ∈ vs.filter (fun a=>a < k) := List.mem_filter.mpr ⟨hit,by simpa using c.isLt⟩
  have only (a) (ha : a ∈ vs.filter (fun v=>v < k)) : a=c.val := by
    obtain ⟨h,p⟩ := List.mem_filter.mp ha
    exact uniq a h (by simpa using p)
  generalize he : vs.filter (fun a=>decide (a < k))=ws at nd' here only ⊢
  cases ws with
  | nil => simp at here
  | cons a rest =>
    have aeq := only a (by simp)
    cases rest with
    | nil => simp [aeq]
    | cons b tail => have beq := only b (by simp);simp_all

lemma one (src dst : Fin m → Fin k) (s : ℕ) (hs : 0 < s) (hn : ∀ e,src e ≠ dst e)
    (H : Fin m → ℕ → ℤ) (hu : unit s H) (c : Fin k) (b : Bool)
    (hsla : slack src dst s c (fun e t=>sign b*H e t)) :
    ∃ u : List (ℕ×Bool), (∀ z ∈ u,z.1 < n k m s) ∧ u.filter (fun z=>z.1 < k)=[(c.val,b)] ∧
      (∀ j,unit s (view (vertex src dst s) H (disp (u.take j)))) ∧
      u.length ≤ 1+(List.finRange m).countP (fun e=>src e==c || dst e==c)*(s-1) := by
  classical
  let F := fun e t=>sign b*H e t
  let S := support src dst s c F
  have uf : unit s F := fun e t ht => ((orientation b (H e (t+1)) (H e t)).2).trans (hu e t ht)
  obtain ⟨vs,allv,nd,pre⟩ := arrange (lower s (vertex src dst s) F) (priority src s c) S (down src dst s c F uf hs hn hsla)
  have mem (a) : a ∈ vs ↔ a ∈ S := by rw [←allv];simp
  let u := vs.map (fun v=>(v,b))
  have selected := filtered_single vs nd c ((mem _).mpr ((mem_term src dst s c F c).mpr rfl)) (by
    intro a ha hk
    have eq := (mem_term src dst s c F ⟨a,hk⟩).mp ((mem a).mp ha)
    exact congrArg Fin.val eq)
  refine ⟨u,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact within src dst s c F ((mem a).mp ha)
  · change (vs.map (fun v=>(v,b))).filter _ = _
    rw [List.filter_map]
    change (vs.filter (fun v=>v < k)).map (fun v=>(v,b)) = _
    rw [selected];rfl
  · intro j
    let T := (vs.take j).toFinset
    have close : ∀ a ∈ T,∀ z,lower s (vertex src dst s) F z a → z ∈ T := by
      intro a ha z h;exact List.mem_toFinset.mpr (pre j a (List.mem_toFinset.mp ha) z h)
    have ok := shifted_unit uf T close
    have ev (e : Fin m) (t : ℕ) : view (vertex src dst s) H (disp (u.take j)) e t =
        sign b*(F e t+if vertex src dst s e t ∈ T then 2 else 0) := by
      unfold view
      change H e t+2*disp ((vs.map (fun v=>(v,b))).take j) _ = _
      rw [←List.map_take,disp_uniform _ _ _ (show (vs.take j).Nodup from nd.take)]
      by_cases h : vertex src dst s e t ∈ vs.take j <;> cases b <;> simp [F,T,sign,h] <;> omega
    intro e t ht
    rw [ev,ev,(orientation b _ _).2]
    exact ok e t ht
  · have card := List.toFinset_card_of_nodup nd
    rw [allv] at card
    have h := cap src dst s c F
    simpa [u,←card,S] using h

end PEqualNP.Outside.L_pcx_618.Lift.Move

namespace PEqualNP.Outside.L_pcx_618.Lift.Word
open Flat Seed Region Move
variable {k m : ℕ}
abbrev Letter (k : ℕ) := Fin k × Bool
def word (w : List (Letter k)) := w.map (fun z=>(z.1.val,z.2))
def projection (k : ℕ) (u : List (ℕ×Bool)) := u.filter (fun z=>z.1 < k)
lemma disp_projection (u : List (ℕ×Bool)) (a : Fin k) : disp (projection k u) a.val=disp u a.val := by
  induction u with
  | nil => simp [projection,disp]
  | cons z u ih =>
    rcases z with ⟨v,b⟩
    by_cases h : v < k
    · simpa [projection,List.filter_cons,h,disp] using congrArg (fun x=>(if v=a.val then sign b else 0)+x) ih
    · have ne : v ≠ a.val := by have := a.isLt;omega
      simpa [projection,List.filter_cons,h,disp,ne] using ih
lemma match_prefix (u : List (ℕ×Bool)) (j : ℕ) (hj : j ≤ (projection k u).length) :
    ∃ t ≤ u.length, projection k (u.take t)=(projection k u).take j := by
  induction u generalizing j with
  | nil => exact ⟨0,by simp,by simp [projection]⟩
  | cons z u ih =>
    cases j with
    | zero => exact ⟨0,by simp,by simp [projection]⟩
    | succ j =>
      by_cases h : z.1 < k
      · have len : j ≤ (projection k u).length := by simpa [projection,h] using hj
        obtain ⟨t,ht,eq⟩ := ih j len
        exact ⟨t+1,by simpa using ht,by simpa [projection,h] using congrArg (List.cons z) eq⟩
      · have len : j+1 ≤ (projection k u).length := by simpa [projection,h] using hj
        obtain ⟨t,ht,eq⟩ := ih (j+1) len
        exact ⟨t+1,by simpa using ht,by simpa [projection,h] using eq⟩

def good (src dst : Fin m → Fin k) (s : ℕ) (p : Fin m → Fin (s+1)) (w : List (Letter k)) :=
  ∀ j ≤ w.length,∀ e : Fin m, let d := (p e).val + disp ((word w).take j) (dst e).val - disp ((word w).take j) (src e).val
    0 ≤ d ∧ d ≤ (s:ℤ)
def cost (src dst : Fin m → Fin k) (s : ℕ) (w : List (Letter k)) :=
  (w.map (fun z=>(List.finRange m).countP (fun e=>src e==z.1 || dst e==z.1)*(s-1))).sum
def liftedRun (src dst : Fin m → Fin k) (s : ℕ) (A : Fin m → ℕ → ℤ) (w : List (Letter k)) (u : List (ℕ×Bool)) :=
  (∀ a ∈ u,a.1 < n k m s) ∧ projection k u=word w ∧ ∀ j ≤ u.length, unit s (view (vertex src dst s) A (disp (u.take j)))
lemma append_unit (src dst : Fin m → Fin k) (s : ℕ) (A : Fin m → ℕ → ℤ) (u v : List (ℕ×Bool))
    (ok : ∀ j ≤ u.length,unit s (view (vertex src dst s) A (disp (u.take j))))
    (add : ∀ j,unit s (view (vertex src dst s) (view (vertex src dst s) A (disp u)) (disp (v.take j)))) :
    ∀ j ≤ (u++v).length,unit s (view (vertex src dst s) A (disp ((u++v).take j))) := by
  intro j hj
  by_cases h : j ≤ u.length
  · rw [List.take_append_of_le_length h];exact ok j h
  · rw [List.take_append, List.take_of_length_le (by omega : u.length ≤ j)]
    intro e t ht
    have d := add (j-u.length) e t ht
    unfold view at d ⊢
    simpa only [disp_append,mul_add,add_assoc] using d

lemma necessary (src dst : Fin m → Fin k) (s : ℕ) (hs : 0 < s) (p : Fin m → Fin (s+1))
    (A : Fin m → ℕ → ℤ) (endpts : ∀ e,A e s-A e 0=2*((p e).val:ℤ)-(s:ℤ))
    (w : List (Letter k)) (u : List (ℕ×Bool)) (run : liftedRun src dst s A w u) :
    good src dst s p w := by
  obtain ⟨_,proj,h⟩ := run
  intro j hj e
  have len : j ≤ (projection k u).length := by simpa [proj,word] using hj
  obtain ⟨t,ht,cut⟩ := match_prefix u j len
  rw [proj] at cut
  have de (a : Fin k) : disp (u.take t) a.val=disp ((word w).take j) a.val := by
    rw [←disp_projection (u.take t) a,cut]
  have sp := abs_le.mp (span (h t ht) e s le_rfl)
  unfold view at sp
  rw [vertex_end _ _ _ hs,vertex_zero,de,de] at sp
  have ep := endpts e
  dsimp
  omega

lemma extend (src dst : Fin m → Fin k) (s : ℕ) (hs : 0 < s) (hn : ∀ e,src e ≠ dst e)
    (p : Fin m → Fin (s+1)) (A : Fin m → ℕ → ℤ) (au : unit s A)
    (endpts : ∀ e,A e s-A e 0 = 2*((p e).val:ℤ)-(s:ℤ))
    (w : List (Letter k)) (g : good src dst s p w) :
    ∃ u,liftedRun src dst s A w u ∧ u.length ≤ w.length+cost src dst s w := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨[],⟨by simp,by simp [word,projection],?_⟩,by simp [cost]⟩
    intro j hj;simpa [unit,view,disp] using au
  | append_singleton w z ih =>
    obtain ⟨c,b⟩ := z
    have old : good src dst s p w := by
      intro j hj e
      have eq := g j (by simp;omega) e
      have wp : word (w++[(c,b)])=word w++[(c.val,b)] := by simp [word]
      rw [wp,List.take_append_of_le_length (by simpa [word] using hj : j ≤ (word w).length)] at eq
      exact eq
    obtain ⟨u,⟨bounded,proj,ok⟩,ucost⟩ := ih old
    let H := view (vertex src dst s) A (disp u)
    have hu : unit s H := by simpa [H] using ok u.length le_rfl
    have d (a : Fin k) : disp u a.val=disp (word w) a.val := by rw [←disp_projection u a,proj]
    have endH (e) : H e s-H e 0=2*((p e).val+disp (word w) (dst e).val-disp (word w) (src e).val)-(s:ℤ) := by
      dsimp [H,view]
      rw [vertex_end _ _ _ hs,vertex_zero,d,d]
      have h := endpts e
      omega
    have slack' : slack src dst s c (fun e t=>sign b*H e t) := by
      intro e
      have chk := g (w++[(c,b)]).length le_rfl e
      have ln : (w++[(c,b)]).length=(word (w++[(c,b)])).length := by simp [word]
      rw [ln,List.take_length] at chk
      change 0 ≤ _ ∧ _ ≤ _ at chk
      have wapp : word (w++[(c,b)])=word w++[(c.val,b)] := by simp [word]
      rw [wapp,disp_append,disp_append,disp_one,disp_one] at chk
      have lim := endH e
      have ne := hn e
      constructor
      · intro same
        have dn : (dst e).val ≠ c.val := fun h=>ne (same.trans (Fin.ext h).symm)
        rw [same] at lim
        cases b <;> simp [same,dn,Ne.symm dn,sign] at chk ⊢ <;> omega
      · intro same
        have sn : (src e).val ≠ c.val := fun h=>ne ((Fin.ext h).trans same.symm)
        rw [same] at lim
        cases b <;> simp [same,sn,Ne.symm sn,sign] at chk ⊢ <;> omega
    obtain ⟨v,vbound,vproj,vok,vcost⟩ := one src dst s hs hn H hu c b slack'
    refine ⟨u++v,⟨?_,?_,append_unit src dst s A u v ok vok⟩,?_⟩
    · intro a ha;rcases List.mem_append.mp ha with h|h;exact bounded _ h;exact vbound _ h
    · simpa only [projection,word,List.filter_append,List.map_append,List.map_cons,List.map_nil] using congrArg₂ (fun xs ys : List (ℕ×Bool) => xs++ys) proj vproj
    · simp [cost] at ucost ⊢
      omega
end PEqualNP.Outside.L_pcx_618.Lift.Word

namespace PEqualNP.Outside.L_pcx_618.Lift.Word
open Flat Seed
variable {k m : ℕ}
def physical (src dst : Fin m → Fin k) (s : ℕ) (g : ℕ → Fin 3) (w : List (Letter k)) (u : List (ℕ×Bool)) :=
  (∀ a ∈ u,a.1 < n k m s) ∧ projection k u=word w ∧ ∀ j ≤ u.length,
    proper src dst s (fun a=>tone (((g a).val:ℤ)+2*disp (u.take j) a))
lemma bridge (src dst : Fin m → Fin k) (s : ℕ) (hn : ∀ e,src e ≠ dst e) (g : ℕ → Fin 3)
    (ok : proper src dst s g) (w : List (Letter k)) (u : List (ℕ×Bool)) :
    physical src dst s g w u ↔ liftedRun src dst s (heights g (vertex src dst s)) w u := by
  constructor
  · rintro ⟨len,pr,leg⟩
    exact ⟨len,pr,fun j hj => all_prefix (vertex_ne src dst s hn) g ok u leg j hj⟩
  · rintro ⟨len,pr,leg⟩
    refine ⟨len,pr,?_⟩
    intro j hj e t ht
    have un := tone_proper (leg j hj e t ht)
    have eq (a : ℕ) (ha : a ≤ s) : tone (view (vertex src dst s) (heights g (vertex src dst s)) (disp (u.take j)) e a)=
        tone (((g (vertex src dst s e a)).val:ℤ)+2*disp (u.take j) (vertex src dst s e a)) := by
      apply tone_shift
      rw [residue s g _ ok e a ha,Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (g (vertex src dst s e a)).isLt)]
    exact fun h => un ((eq (t+1) (by omega)).trans (h.symm.trans (eq t (by omega)).symm))

theorem finish (k m s : ℕ) (hs : 0 < s) (src dst : Fin m → Fin k) (hn : ∀ e,src e ≠ dst e)
    (p : Fin m → Fin (s+1)) (g : ℕ → Fin 3) (ok : proper src dst s g)
    (counts : ∀ e : Fin m,(List.range s).countP (fun t=>forward (g (vertex src dst s e t)) (g (vertex src dst s e (t+1))))=(p e).val)
    (w : List (Letter k)) :
    ((∃ u,physical src dst s g w u) ↔ good src dst s p w) ∧
      (good src dst s p w → ∃ u,physical src dst s g w u ∧ u.length ≤ w.length+cost src dst s w) := by
  let A := heights g (vertex src dst s)
  have endpts (e) : A e s-A e 0 = 2*((p e).val:ℤ)-(s:ℤ) := by
    have h := height_count g (vertex src dst s) e s
    rwa [counts] at h
  have suff (test : good src dst s p w) : ∃ u,physical src dst s g w u ∧ u.length ≤ w.length+cost src dst s w := by
    obtain ⟨u,leg,lim⟩ := extend src dst s hs hn p A (initial_unit s g _) endpts w test
    exact ⟨u,(bridge src dst s hn g ok w u).mpr leg,lim⟩
  refine ⟨⟨?_,fun h=>by obtain ⟨u,good,_⟩ := suff h;exact ⟨u,good⟩⟩,suff⟩
  rintro ⟨u,leg⟩
  exact necessary src dst s hs p A endpts w u ((bridge src dst s hn g ok w u).mp leg)
end PEqualNP.Outside.L_pcx_618.Lift.Word


namespace PEqualNP.Outside.L_pcx_618.Lift.Initial

private def shade (a p t : ℕ) : Fin 3 :=
  ⟨(a + min t p + 2*(t-p)) % 3, Nat.mod_lt _ (by decide)⟩

private theorem forward (a p t : ℕ) :
    ((shade a p (t+1)).val == ((shade a p t).val + 1) % 3) = decide (t < p) := by
  by_cases h : t < p
  · have h' : t+1 ≤ p := by omega
    simp [shade, Nat.min_eq_left h', Nat.min_eq_left (Nat.le_of_lt h), h,
      Nat.sub_eq_zero_of_le h', Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
    omega
  · have h' : p ≤ t := by omega
    simp [shade, Nat.min_eq_right h', Nat.min_eq_right (show p ≤ t+1 by omega), h]
    omega

private theorem changes (a p t : ℕ) : shade a p t ≠ shade a p (t+1) := by
  intro he
  have hh := congrArg Fin.val he
  by_cases h : t < p
  · have h' : t+1 ≤ p := by omega
    simp [shade, Nat.min_eq_left h', Nat.min_eq_left (Nat.le_of_lt h)] at hh
    omega
  · have h' : p ≤ t := by omega
    simp [shade, Nat.min_eq_right h', Nat.min_eq_right (show p ≤ t+1 by omega)] at hh
    omega

private theorem countPrefix (n p : ℕ) :
    (List.range n).countP (fun t => decide (t < p)) = min n p := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : n < p
    · simp [List.range_succ, List.countP_append, ih, h, Nat.min_eq_left (Nat.le_of_lt h),
        Nat.min_eq_left (show n+1 ≤ p by omega)]
    · simp [List.range_succ, List.countP_append, ih, h, Nat.min_eq_right (Nat.le_of_not_gt h),
        Nat.min_eq_right (show p ≤ n+1 by omega)]

private theorem blockUnique {d i j a b : ℕ} (ha : a < d) (hb : b < d)
    (h : i*d+a = j*d+b) : i = j ∧ a = b := by
  have hi : i = j := by
    rcases lt_trichotomy i j with hij | hij | hji
    · have z := Nat.mul_le_mul_right d (show i+1 ≤ j by omega)
      rw [Nat.add_mul, one_mul] at z
      omega
    · exact hij
    · have z := Nat.mul_le_mul_right d (show j+1 ≤ i by omega)
      rw [Nat.add_mul, one_mul] at z
      omega
  subst j
  exact ⟨rfl, by omega⟩

theorem realize (k m s : ℕ) (hs : 0 < s) (src dst : Fin m → Fin k)
    (start : Fin k → Fin 3) (p : Fin m → Fin (s+1))
    (allowed : ∀ e, ((start (src e)).val + (p e).val + 2*(s-(p e).val)) % 3 =
      (start (dst e)).val) :
    let n := k+m*(s-1)
    let v := fun (e : Fin m) (t : ℕ) =>
      if t = 0 then (src e).val else if t = s then (dst e).val else k+e.val*(s-1)+(t-1)
    let proper := fun g : ℕ → Fin 3 => ∀ e t, t < s → g (v e t) ≠ g (v e (t+1))
    ∃ f : List (Fin 3), f.length = n ∧ (∀ i : Fin k, f.getD i.val 0 = start i) ∧
      proper (fun a => f.getD a 0) ∧ ∀ e : Fin m, (List.range s).countP (fun t =>
        (f.getD (v e (t+1)) 0).val == ((f.getD (v e t) 0).val + 1) % 3) = (p e).val := by
  classical
  dsimp only
  let d := s-1
  let n := k+m*d
  let point := fun (e : Fin m) (t : ℕ) =>
    if t = 0 then (src e).val else if t = s then (dst e).val else k+e.val*d+(t-1)
  let decodes := fun (x : ℕ) (z : Fin m × ℕ) =>
    0 < z.2 ∧ z.2 < s ∧ x = k+z.1.val*d+(z.2-1)
  let color := fun x : ℕ => if h : x < k then start ⟨x,h⟩ else
    if h' : ∃ z, decodes x z then
      let z := Classical.choose h'
      shade (start (src z.1)).val (p z.1).val z.2
    else 0
  let f := List.ofFn (fun i : Fin n => color i.val)
  have get (x : ℕ) (h : x < n) : f.getD x 0 = color x := by
    have hx : x < f.length := by simpa [f] using h
    rw [List.getD_eq_getElem _ _ hx]
    simp [f]
  have hk : k ≤ n := Nat.le_add_right _ _
  have term (i : Fin k) : f.getD i.val 0 = start i := by
    rw [get i.val (by have := i.isLt; omega)]
    simp [color, i.isLt]
  have path (e : Fin m) (t : ℕ) (ht : t ≤ s) :
      f.getD (point e t) 0 = shade (start (src e)).val (p e).val t := by
    by_cases h0 : t = 0
    · subst t
      simpa [point,shade, Nat.mod_eq_of_lt (start (src e)).isLt] using term (src e)
    by_cases he : t = s
    · subst t
      have hp : (p e).val ≤ s := by have := (p e).isLt; omega
      rw [show point e s = (dst e).val by simp [point,h0], term]
      apply Fin.ext
      simpa [shade,Nat.min_eq_right hp] using (allowed e).symm
    let x := k+e.val*d+(t-1)
    have hd : t-1 < d := by dsimp [d]; omega
    have hx : x < n := by
      have z := Nat.mul_le_mul_right d (show e.val+1 ≤ m from e.isLt)
      rw [Nat.add_mul,one_mul] at z
      dsimp [n,x]
      omega
    have hl : ¬x < k := by dsimp [x]; omega
    have pre : ∃ z, decodes x z := ⟨(e,t), by dsimp [decodes,x]; exact ⟨by omega,by omega,rfl⟩⟩
    let z := Classical.choose pre
    have spec : decodes x z := Classical.choose_spec pre
    obtain ⟨hz0,hzs,hze⟩ := spec
    have bz : z.2-1 < d := by dsimp [d]; omega
    have hn : e.val*d+(t-1) = z.1.val*d+(z.2-1) := by dsimp [x] at hze; omega
    obtain ⟨hi, hj⟩ := blockUnique hd bz hn
    have h1 : z.1 = e := Fin.ext hi.symm
    have h2 : z.2 = t := by omega
    rw [show point e t = x by simp [point,h0,he,x], get _ hx]
    simpa only [color, dif_neg hl, dif_pos pre] using
      (show shade (start (src z.1)).val (p z.1).val z.2 = _ by rw [h1,h2])
  refine ⟨f, by simp [f,n,d], term, ?_, ?_⟩
  · intro e t ht
    change f.getD (point e t) 0 ≠ f.getD (point e (t+1)) 0
    rw [path _ _ (by omega), path _ _ (by omega)]
    exact changes _ _ _
  · intro e
    change (List.range s).countP (fun t =>
      (f.getD (point e (t+1)) 0).val == ((f.getD (point e t) 0).val + 1) % 3) = (p e).val
    calc
      _ = (List.range s).countP (fun t => decide (t < (p e).val)) := by
        apply List.countP_congr
        intro t ht
        have ht' := List.mem_range.mp ht
        rw [path _ _ (by omega),path _ _ (by omega)]
        rw [forward]
      _ = _ := by rw [countPrefix,Nat.min_eq_right (by have := (p e).isLt; omega)]
end PEqualNP.Outside.L_pcx_618.Lift.Initial

namespace PEqualNP.Outside.L_pcx_618.Lift
lemma specialize : ∀ (k m s : ℕ), 0 < s →
  ∀ (src dst : Fin m → Fin k), (∀ e, src e ≠ dst e) →
  ∀ (start : Fin k → Fin 3) (p : Fin m → Fin (s+1)),
  (∀ e, ((start (src e)).val + (p e).val + 2*(s-(p e).val)) % 3 =
    (start (dst e)).val) →
  let n := k+m*(s-1)
  let v := fun (e : Fin m) (t : ℕ) =>
    if t = 0 then (src e).val else if t = s then (dst e).val else k+e.val*(s-1)+(t-1)
  let proper := fun g : ℕ → Fin 3 => ∀ e t, t < s → g (v e t) ≠ g (v e (t+1))
  let fits := fun f : List (Fin 3) =>
    f.length = n ∧ (∀ i : Fin k, f.getD i.val 0 = start i) ∧ proper (fun a => f.getD a 0) ∧
    ∀ e : Fin m, (List.range s).countP (fun t =>
      (f.getD (v e (t+1)) 0).val == ((f.getD (v e t) 0).val + 1) % 3) = (p e).val
  let offset := fun (u : List (ℕ × Bool)) (t a : ℕ) =>
    ((u.take t).map (fun z => if z.1 = a then (if z.2 then (1 : ℤ) else -1) else 0)).sum
  (∃ f, fits f) ∧ ∀ f, fits f → ∀ w : List (Fin k × Bool),
    let word := w.map (fun z => (z.1.val,z.2))
    let run := fun u : List (ℕ × Bool) =>
      (∀ z ∈ u, z.1 < n) ∧ u.filter (fun z => z.1 < k) = word ∧
      ∀ t ≤ u.length, proper (fun a => Fin.ofNat 3
        (((((f.getD a 0).val : ℤ) + 2 * offset u t a) % 3).toNat))
    let test := ∀ t ≤ w.length, ∀ e : Fin m,
      let count := ((p e).val : ℤ) + offset word t (dst e).val - offset word t (src e).val
      0 ≤ count ∧ count ≤ (s : ℤ)
    ((∃ u, run u) ↔ test) ∧
    (test → ∃ u, run u ∧ u.length ≤ w.length +
      (w.map (fun z => (List.finRange m).countP (fun e => src e == z.1 || dst e == z.1) *
        (s-1))).sum) := by
  intro k m s hs src dst hn start p allowed
  constructor
  · exact Initial.realize k m s hs src dst start p allowed
  · intro f fits w
    exact Word.finish k m s hs src dst hn p (fun a=>f.getD a 0) fits.2.2.1 fits.2.2.2 w

end PEqualNP.Outside.L_pcx_618.Lift

namespace PEqualNP.Outside.L_pcx_618

def leftPort {r : ℕ} (i : Fin r) : Fin (2*r) :=
  ⟨i.val, by have := i.isLt; omega⟩

def rightPort {r : ℕ} (j : Fin r) : Fin (2*r) :=
  ⟨r+j.val, by have := j.isLt; omega⟩

def src (r : ℕ) (e : Fin (r*r)) : Fin (2*r) :=
  leftPort (finProdFinEquiv.symm e).1

def dst (r : ℕ) (e : Fin (r*r)) : Fin (2*r) :=
  rightPort (finProdFinEquiv.symm e).2

def point (r s : ℕ) (i j : Fin r) (t : ℕ) :=
  if t = 0 then i.val else if t = s then r+j.val
  else 2*r+(i.val*r+j.val)*(s-1)+(t-1)

def proper (r s : ℕ) (g : ℕ → Fin 3) :=
  ∀ (i j : Fin r) (t : ℕ), t < s → g (point r s i j t) ≠ g (point r s i j (t+1))

def delta {r : ℕ} (w : List (Fin (2*r))) (q a : ℕ) : ℤ :=
  ((w.take q).map (fun x => if x.val = a then (1 : ℤ) else 0)).sum

def test {r m : ℕ} (A : Fin r → Fin r → Fin m) (w : List (Fin (2*r))) :=
  ∀ q ≤ w.length, ∀ i j : Fin r,
    0 ≤ (3*(A i j).val : ℤ) + delta w q (r+j.val) - delta w q i.val ∧
    (3*(A i j).val : ℤ) + delta w q (r+j.val) - delta w q i.val ≤ (6*m : ℤ)

def run (r m : ℕ) (f : List (Fin 3)) (u : List (ℕ × Bool)) (w : List (Fin (2*r))) :=
  (∀ z ∈ u, z.1 < 2*r+r*r*(6*m-1)) ∧
  u.filter (fun z => z.1 < 2*r) = w.map (fun i => (i.val,true)) ∧
  ∀ t ≤ u.length, proper r (6*m) (fun a =>
    let h := ((u.take t).map (fun z =>
      if z.1 = a then (if z.2 then (1 : ℤ) else -1) else 0)).sum
    Fin.ofNat 3 (((((f.getD a 0).val : ℤ) + 2*h) % 3).toNat))

lemma vertex_pair (r s : ℕ) (i j : Fin r) (t : ℕ) :
    Lift.Flat.vertex (src r) (dst r) s (finProdFinEquiv (i,j)) t = point r s i j t := by
  simp only [Lift.Flat.vertex, src, dst, Equiv.symm_apply_apply]
  simp [leftPort, rightPort, point, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]

lemma proper_equiv (r s : ℕ) (g : ℕ → Fin 3) :
    Lift.Flat.proper (src r) (dst r) s g ↔ proper r s g := by
  constructor
  · intro h i j t ht
    simpa only [vertex_pair] using h (finProdFinEquiv (i,j)) t ht
  · intro h e t ht
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective e
    simpa only [vertex_pair] using h i j t ht

lemma construction (r m : ℕ) (hm : 2 ≤ m) :
    ∃ F : (Fin r → Fin r → Fin m) → List (Fin 3),
      (∀ A, (F A).length = 2*r+r*r*(6*m-1) ∧
        proper r (6*m) (fun a => (F A).getD a 0) ∧
        ∀ i : Fin (2*r), (F A).getD i.val 0 = 0) ∧
      ∀ A w, (∃ u, run r m (F A) u w) ↔ test A w := by
  classical
  let p := fun (A : Fin r → Fin r → Fin m) (e : Fin (r*r)) =>
    (⟨3*(A (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2).val,
      by have := (A (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2).isLt
         omega⟩ : Fin (6*m+1))
  have hs : 0 < 6*m := by omega
  have hn : ∀ e, src r e ≠ dst r e := by
    intro e h
    have eq := congrArg Fin.val h
    have hi := (finProdFinEquiv.symm e).1.isLt
    dsimp [src,dst,leftPort,rightPort] at eq
    omega
  have allowed (A) (e) :
      ((0 : Fin 3).val + (p A e).val + 2*(6*m-(p A e).val)) % 3 = (0 : Fin 3).val := by
    have ha := (A (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2).isLt
    dsimp [p]
    omega
  have lift (A) := Lift.specialize (2*r) (r*r) (6*m) hs (src r) (dst r) hn
    (fun _ => 0) (p A) (allowed A)
  choose F hF using fun A => (lift A).1
  refine ⟨F, ?_, ?_⟩
  · intro A
    exact ⟨(hF A).1, (proper_equiv _ _ _).mp (hF A).2.2.1, (hF A).2.1⟩
  · intro A w
    have H := ((lift A).2 (F A) (hF A) (w.map (fun i => (i,true)))).1
    have phys : (∃ u, run r m (F A) u w) ↔
        ∃ u, Lift.Word.physical (src r) (dst r) (6*m) (fun a => (F A).getD a 0)
          (w.map (fun i => (i,true))) u := by
      apply exists_congr
      intro u
      simp only [run, Lift.Word.physical, Lift.Flat.n, Lift.Word.projection,
        Lift.Word.word, List.map_map, Function.comp_def, Lift.Flat.tone, Lift.Flat.disp,
        Lift.Flat.sign, proper_equiv]
    rw [phys]
    change _ ↔ test A w
    have H' : (∃ u, Lift.Word.physical (src r) (dst r) (6*m)
        (fun a => (F A).getD a 0) (w.map (fun i => (i,true))) u) ↔
        Lift.Word.good (src r) (dst r) (6*m) (p A) (w.map (fun i => (i,true))) := H
    rw [H']
    unfold test Lift.Word.good
    simp only [List.length_map]
    apply forall_congr'
    intro q
    apply forall_congr'
    intro hq
    constructor
    · intro h i j
      have he := h (finProdFinEquiv (i,j))
      simpa [p, src, dst, leftPort, rightPort, delta, Lift.Word.word,
        Lift.Flat.disp, Lift.Flat.sign, ← List.map_take, List.map_map, Function.comp_def] using he
    · intro h e
      obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective e
      simpa [p, src, dst, leftPort, rightPort, delta, Lift.Word.word,
        Lift.Flat.disp, Lift.Flat.sign, ← List.map_take, List.map_map, Function.comp_def] using h i j

lemma threshold_encoding_card_le (r m b : ℕ)
    (enc : (Fin r → Fin r → Fin m) → Fin b)
    (dec : Fin b → Fin r → Fin r → Fin m → Bool)
    (h : ∀ A i j t, dec (enc A) i j t = true ↔ t ≤ A i j) :
    m ^ (r * r) ≤ b := by
  have hinj : Function.Injective enc := by
    intro A B hab
    funext i j
    apply le_antisymm
    · apply (h B i j (A i j)).mp
      rw [← hab]
      exact (h A i j (A i j)).mpr le_rfl
    · apply (h A i j (B i j)).mp
      rw [hab]
      exact (h B i j (B i j)).mpr le_rfl
  have hc := Fintype.card_le_of_injective enc hinj
  simpa [Fintype.card_fun, pow_mul] using hc

def probeD {n : ℕ} (xs : List (Fin n)) (v : ℕ) : ℤ :=
  (xs.map (fun x => if x.val = v then (1 : ℤ) else 0)).sum

lemma probeD_nonneg {n : ℕ} (xs : List (Fin n)) (v : ℕ) :
    0 ≤ probeD xs v := by
  apply List.sum_nonneg
  simp only [List.mem_map]
  rintro x ⟨y, hy, rfl⟩
  split <;> omega

lemma probeD_append {n : ℕ} (xs ys : List (Fin n)) (v : ℕ) :
    probeD (xs ++ ys) v = probeD xs v + probeD ys v := by
  simp [probeD, List.map_append, List.sum_append]

lemma probeD_replicate {n : ℕ} (k : ℕ) (x : Fin n) (v : ℕ) :
    probeD (List.replicate k x) v = if x.val = v then (k : ℤ) else 0 := by
  by_cases h : x.val = v <;> simp [probeD, h]

lemma probeD_take_le {n : ℕ} (xs : List (Fin n)) (q v : ℕ) :
    probeD (xs.take q) v ≤ probeD xs v := by
  have h := probeD_nonneg (xs.drop q) v
  have he := probeD_append (xs.take q) (xs.drop q) v
  rw [List.take_append_drop] at he
  omega

def probeDest {r : ℕ} (m : ℕ) (j : Fin r) : List (Fin (2*r)) :=
  (List.ofFn (fun b : Fin r =>
    List.replicate (if b = j then 0 else 3*m)
      (⟨r+b.val, by omega⟩ : Fin (2*r)))).flatten

def thresholdProbe {r : ℕ} (m : ℕ) (i j : Fin r) (t : Fin m) :
    List (Fin (2*r)) :=
  probeDest m j ++ List.replicate (3*t.val) ⟨i.val, by omega⟩

lemma probeDest_source {r : ℕ} (m : ℕ) (j a : Fin r) :
    probeD (probeDest m j) a.val = 0 := by
  simp only [probeDest, probeD, List.map_flatten, List.sum_flatten,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply, List.map_replicate,
    List.sum_replicate]
  apply Finset.sum_eq_zero
  intro b hb
  have h : ¬r + b.val = a.val := by omega
  simp [h]

lemma probeDest_destination {r : ℕ} (m : ℕ) (j b : Fin r) :
    probeD (probeDest m j) (r+b.val) = if b = j then 0 else (3*m : ℤ) := by
  simp only [probeDest, probeD, List.map_flatten, List.sum_flatten,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply, List.map_replicate,
    List.sum_replicate]
  have he (a : Fin r) : r + a.val = r + b.val ↔ a = b := by
    simp [Fin.ext_iff]
  simp_rw [he]
  simp only [ite_smul, nsmul_eq_mul]
  rw [Finset.sum_eq_single b]
  · split <;> simp_all
  · intro c hc hcb
    simp [hcb]
  · simp

lemma probeDest_length {r : ℕ} (m : ℕ) (j : Fin r) :
    (probeDest m j).length ≤ 3*m*r := by
  simp only [probeDest, List.length_flatten, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, List.length_replicate]
  calc
    ∑ b : Fin r, (if b = j then 0 else 3*m) ≤ ∑ _b : Fin r, 3*m := by
      apply Finset.sum_le_sum
      intro b hb
      split <;> omega
    _ = 3*m*r := by simp [Nat.mul_comm]

lemma thresholdProbe_length {r m : ℕ} (hr : 0 < r) (i j : Fin r) (t : Fin m) :
    (thresholdProbe m i j t).length ≤ 6*m*r := by
  have hd := probeDest_length m j
  have ht := t.isLt
  simp only [thresholdProbe, List.length_append, List.length_replicate]
  have hm : m ≤ m*r := by exact Nat.le_mul_of_pos_right m hr
  simp only [Nat.mul_assoc] at hd ⊢
  omega

lemma thresholdProbe_test {r m : ℕ} (hm : 2 ≤ m)
    (A : Fin r → Fin r → Fin m) (i j : Fin r) (t : Fin m) :
    (∀ q ≤ (thresholdProbe m i j t).length, ∀ a b : Fin r,
      0 ≤ (3*(A a b).val : ℤ) +
        probeD ((thresholdProbe m i j t).take q) (r+b.val) -
        probeD ((thresholdProbe m i j t).take q) a.val ∧
      (3*(A a b).val : ℤ) +
        probeD ((thresholdProbe m i j t).take q) (r+b.val) -
        probeD ((thresholdProbe m i j t).take q) a.val ≤ (6*m : ℤ)) ↔
      t ≤ A i j := by
  constructor
  · intro h
    have he := (h (thresholdProbe m i j t).length (by omega) i j).1
    simp only [List.take_length, thresholdProbe, probeD_append,
      probeDest_source, probeDest_destination, ite_true, probeD_replicate] at he
    have hne : ¬i.val = r+j.val := by omega
    simp only [hne, ite_false] at he
    change t.val ≤ (A i j).val
    omega
  · intro ht q hq a b
    have hA : (A a b).val < m := (A a b).isLt
    have ht' : t.val ≤ (A i j).val := ht
    have htm : t.val < m := t.isLt
    have hzero := probeDest_source m j a
    have hfull := probeDest_destination m j b
    have hdest0 := probeD_nonneg ((probeDest m j).take q) (r+b.val)
    have hdestle := probeD_take_le (probeDest m j) q (r+b.val)
    have hsrc0 := probeD_nonneg ((probeDest m j).take q) a.val
    have hsrcle := probeD_take_le (probeDest m j) q a.val
    by_cases hphase : q ≤ (probeDest m j).length
    · rw [thresholdProbe, List.take_append_of_le_length hphase]
      have hs : probeD ((probeDest m j).take q) a.val = 0 := by omega
      rw [hs]
      split_ifs at hfull <;> constructor <;> omega
    · have hphase' : (probeDest m j).length ≤ q := by omega
      have hp : (probeDest m j).take q = probeDest m j :=
        List.take_of_length_le hphase'
      rw [thresholdProbe, List.take_append, hp, List.take_replicate,
        probeD_append, probeD_append, probeDest_source,
        probeDest_destination, probeD_replicate, probeD_replicate]
      have hne' : ¬i.val = r+b.val := by omega
      simp only [hne', ite_false, add_zero, zero_add]
      have hc : (min (q - (probeDest m j).length) (3*t.val) : ℕ) ≤ 3*t.val :=
        min_le_right _ _
      by_cases hai : i.val = a.val
      · have hai' : a = i := by exact Fin.ext hai.symm
        subst a
        simp only [ite_true]
        by_cases hbj : b = j
        · subst b
          simp only [ite_true]
          constructor <;> omega
        · simp only [hbj, ite_false]
          constructor <;> omega
      · simp only [hai, ite_false, sub_zero]
        split_ifs <;> constructor <;> omega

end PEqualNP.Outside.L_pcx_618

theorem PEqualNP.Outside.L_pcx_618 :
∀ (r m : ℕ), 0 < r → 2 ≤ m →
  let k := 2*r
  let s := 6*m
  let n := k+r*r*(s-1)
  let v := fun (i j : Fin r) (t : ℕ) =>
    if t = 0 then i.val else if t = s then r+j.val else k+(i.val*r+j.val)*(s-1)+(t-1)
  let proper := fun g : ℕ → Fin 3 =>
    ∀ (i j : Fin r) (t : ℕ), t < s → g (v i j t) ≠ g (v i j (t+1))
  let run := fun (f : List (Fin 3)) (u : List (ℕ × Bool)) (w : List (Fin k)) =>
    (∀ z ∈ u, z.1 < n) ∧ u.filter (fun z => z.1 < k) = w.map (fun i => (i.val,true)) ∧
    ∀ t ≤ u.length, proper (fun a =>
      let h := ((u.take t).map (fun z =>
        if z.1 = a then (if z.2 then (1 : ℤ) else -1) else 0)).sum
      Fin.ofNat 3 (((((f.getD a 0).val : ℤ) + 2*h) % 3).toNat))
  ∃ (F : (Fin r → Fin r → Fin m) → List (Fin 3))
    (probe : Fin r → Fin r → Fin m → List (Fin k)),
    (∀ A, (F A).length = n ∧ proper (fun a => (F A).getD a 0) ∧
      ∀ i : Fin k, (F A).getD i.val 0 = 0) ∧
    (∀ i j t, (probe i j t).length ≤ 6*m*r) ∧
    (∀ A i j t, (∃ u, run (F A) u (probe i j t)) ↔ t ≤ A i j) ∧
    ∀ (b : ℕ) (enc : (Fin r → Fin r → Fin m) → Fin b)
      (dec : Fin b → Fin r → Fin r → Fin m → Bool),
      (∀ A i j t, (dec (enc A) i j t = true ↔ ∃ u, run (F A) u (probe i j t))) →
      m^(r*r) ≤ b := by
  intro r m hr hm
  dsimp only
  obtain ⟨F, hF, hrun⟩ := PEqualNP.Outside.L_pcx_618.construction r m hm
  refine ⟨F, PEqualNP.Outside.L_pcx_618.thresholdProbe m, hF,
    PEqualNP.Outside.L_pcx_618.thresholdProbe_length hr, ?_, ?_⟩
  · intro A i j t
    change (∃ u, PEqualNP.Outside.L_pcx_618.run r m (F A) u
      (PEqualNP.Outside.L_pcx_618.thresholdProbe m i j t)) ↔ t ≤ A i j
    rw [hrun]
    exact PEqualNP.Outside.L_pcx_618.thresholdProbe_test hm A i j t
  · intro b enc dec hdec
    apply PEqualNP.Outside.L_pcx_618.threshold_encoding_card_le r m b enc dec
    intro A i j t
    exact (hdec A i j t).trans ((hrun A _).trans
      (PEqualNP.Outside.L_pcx_618.thresholdProbe_test hm A i j t))
