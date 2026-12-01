import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79144__k12_aux
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d=0 then a &&& b else if d=1 then a ||| b else if d=2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d<2 ∨ (u=true ∧ d<4)
def flipOp (d : Nat) := if d=2 then 3 else if d=3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d=0 ∨ d=1 ∨ (u=true ∧ d=2) ∨ (u=true ∧ d=3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp [bin,flipOp,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d)=d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  all_goals simp_all [flipOp,allowed]
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S={target} ∧ proper target
  | k+1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S=insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k+1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k+1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => simpa using hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k+1 := by
  induction h using Live.ind with
  | stop hp => simp
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Fin 64) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp [bit,zero]
private lemma bit_one (i) : bit i one = true := by unfold bit one; rw [BitVec.getLsbD_allOnes]; simp
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp [bit,neg,i.isLt]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d=0 then bit i a && bit i b else if d=1 then bit i a || bit i b else
      if d=2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp [bit]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a=b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp [nrm,h]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp [neg]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp [nrm,h,bit_neg,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl
    exact h.2 (by simp [neg,zero,one])
  · rintro rfl
    exact h.1 (by simp [neg,zero,one])
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> simp [prime,bit]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e<4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.false_or,
        Bool.or_false,Bool.true_or,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases hx : bit i a <;> cases hy : bit i b <;> simp [hx,hy,bit_neg,bit_prime]
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute (gs : List Gate) (w : List Sig) : List Sig :=
  gs.foldl (fun l g => l ++ [gv l g]) w
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp [bit_bin,bit_zero,bit_one]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by simp [neg,zero,one]
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u=true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a=b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (by simp)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v=zero ∨ v=one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → isNot g=false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g=false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> simp [bit_prime,bit_zero,bit_one]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> simp))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp at hl
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact absurd (mono rfl) (by simp [isNot])
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp [gv,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c=1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' S', k' ≤ k+c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2)
    (mono : u=false → ∀ g ∈ gs, isNot g=false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},by simp,Live.stop hp,by simpa [execute] using hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w++[gv w g]) (fun a ha => legal a (by simp [ha]))
      (fun hu a ha => mono hu a (by simp [ha])) hout
    have rep := gate_rep u w g (legal g (by simp)) (fun hu => mono hu g (by simp))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1)=1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp [h.1],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp [hn] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l++[g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w++[gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (by simp [ha]))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (by simp))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d=0 then combine false a b else if d=1 then combine true a b else
    if d=2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u=true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b=roots
  | p+1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c=combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p+1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p+1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero =>
    obtain rfl := h
    exact start
  | succ p ih =>
    obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h
    exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x::xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s+1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a::b::rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s =>
    obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h
    exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s+1) (a::b::rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s+1) (a::b::rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih =>
    obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h
    exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a::xs)=cost a + mass xs := by
  simp [mass]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k <;> simp [kept,mass_cons]
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a)=a := by
  funext r
  simp [inv]
theorem cost_inv {R} (a : Wire R) : cost (inv a)=cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,if_pos h,if_pos (this.mpr h)]
  · simp only [cost,if_neg h,if_neg (fun x => h (this.mp x))]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u=true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) :
    Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h
  obtain ⟨w,rfl⟩ := g
  cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) :
    Available u bank (combine op a b) := by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using hb
    · simpa [combine] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp [combine]⟩)
    · simpa [combine] using ha
    · simpa [combine] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp [combine]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) :
    Available u (w::bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp [cost,ca,cb,both_constant op ca cb]
    · simp [cost,ca,cb]
    · simp [cost,ca,cb]
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    exact ⟨p+1,_,Reach.two op hp ha hb,Or.inl (by simp),fun _ h => available_cons _ h,
      by simp [cost,ca,cb]⟩
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b=combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x=cost a ∧ cost y=cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
        (∀ v, Available u bank v → Available u next v) ∧
        q+cost a+cost b ≤ p+1+cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,←cx,←cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) :
    x=a ∨ x∈xs := by cases k <;> simp_all [kept]
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q+mass ws ≤ p+s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop =>
    exact ⟨p,bank,hp,hs _ (by simp),by simp [mass,cost,nc]⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,←(eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (by simp)) (hs b (by simp))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v
        apply hs
        rcases mem_kept hh with rfl | hh
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S :=
  fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) =
    kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by
  cases k <;> simp [kept]
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by
  unfold comb
  split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih =>
    simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢
    exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p+s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Row := Fin 64
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn]; simp [r.isLt]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by
  funext r
  exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by
  funext r
  exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) :
    observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r
  simp only [observe,bit_bin,comb]
  split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k <;> simp [kept,hn,ha]
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by
  cases k <;> simp [kept]
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp) hv
      simpa [eqv]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := by simp [rest]
    have ar : a ∉ rest := by simp [rest]
    have br : b ∉ rest := by simp [rest]
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by cases h : kb <;> simp [mid,kept,h,hab,ar]
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases aj : j=a <;>
        by_cases bj : j=b <;> simp_all [ka,kb]
    have hf : bin d a b ∉ tail := by
      intro hz
      exact fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b::tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by simp [ht])
    change Run _ _ _ ((bin d a b::kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a::b::rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (by simp [hab,ar,br,hr]) hv
      ext j
      by_cases ja : j=a <;> by_cases jb : j=b <;> simp_all [er]
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [←table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) :
    table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext
  intro r
  rw [bit_table,bit_prime,bit_table,bit_table]
  cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [←nrm_neg,←this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p+k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => by simpa [or_comm] using sub a hm)
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord=true) : w.map (nrm u)=w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by simpa [plainWord] using List.all_eq_true.mp h a ha)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simpa [plainWord] using nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (by simpa using mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp [List.map_map,Function.comp_def,table_observe]
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,by simp,?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,by simp,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v=a
  · simpa [veq] using hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) :
    bit r (rename f a) = bit (f r) a := bit_table _ _
theorem observe_rename (f : Row → Row) (a : Sig) :
    observe (rename f a) = restrictRows f (observe a) := by funext r; exact bit_rename f a r
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) :
    rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext
  intro r
  simp only [bit_rename,bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) :
    Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simpa using Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm
      obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm
      exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u=false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) :
    ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,by simp,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · cases p : bit r a <;> cases q : bit s a <;> cases u : bit r b <;> cases z : bit s b <;> simp_all
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hp,hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
theorem reach_up {R u} {roots : List (Wire R)} {p bank} (h : Reach false roots p bank) : Reach u roots p bank := by
  have up {bank : List (Wire R)} {a} (h : Available false bank a) : Available u bank a :=
    h.imp id (Or.imp id (fun h => Bool.noConfusion h.1))
  induction h using Reach.ind with
  | start => exact Reach.start
  | two op h ha hb ih => exact Reach.two op ih (up ha) (up hb)
theorem lower_down {u roots T L} (h : Lower true roots T L) : Lower u roots T L := by
  cases u
  · exact fun p bank hr ha => h p bank (reach_up hr) (ha.imp id (Or.imp id (fun h => Bool.noConfusion h.1)))
  · exact h
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop :=
  ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L+1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  have hr' : represented [] v := hr
  exact (hr'.resolve_left (by simp)) hv
theorem mass_append {R} (a b : List (Wire R)) : mass (a++b) = mass a + mass b := by
  simp [mass]
theorem mass_constants {R} (xs : List (Wire R)) (hc : ∀ x ∈ xs, Constant x) :
    mass xs = xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have ha := hc a (by simp)
    simp only [mass_cons,List.length_cons,cost,if_pos ha,ih (fun x hx => hc x (by simp [hx]))]
    omega
theorem lower_slice {u} {roots other : List Sig} {T G : Sig} (pT : proper T) (nT : plainWord T=true) (nR : roots.all plainWord=true) (pG : proper G)
    (r : Row → Row) (eq : rename r T = G)
    (covered : ∀ a ∈ roots, Available u (other.map observe) (observe (rename r a)))
    (singles : Finset Sig) (necessary : ∀ a ∈ singles, Essential T roots a)
    (constant : ∀ a ∈ singles, Constant (observe (rename r a)))
    (L : Nat) (prior : Lower u other G L) : Lower u roots T (L + singles.card) := by
  classical
  intro p bank hh ha
  obtain ⟨k,S,hk,run,sub⟩ := reach_live pT nT nR hh ha
  have subS : singles ⊆ S := by
    intro a hs
    obtain ⟨i,j,hd,hiso⟩ := necessary a hs
    exact raw_required run roots a sub i j hd hiso
  let front := singles.toList ++ (S \ singles).toList
  have nd : front.Nodup := by
    simp only [front,List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro a ha b hb he
    subst b
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  have fe : front.toFinset=S := by ext a; simp [front,Finset.union_sdiff_of_subset subS]
  have run' := list_run run front nd fe
  have gc : restrictRows r (observe T) = observe G := (observe_rename _ _).symm.trans (congrArg observe eq)
  have supp : supply u (other.map observe) ((front.map observe).map (restrictRows r)) := by
    intro v hv
    obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
    rw [←observe_rename]
    exact covered a (sub _ (fe ▸ List.mem_toFinset.mpr hmem))
  have bound := projected_bound r run' (gc ▸ observe_proper pG) Reach.start supp
    (L:=L) (gc ▸ prior)
  have massLo : singles.card ≤ mass ((front.map observe).map (restrictRows r)) := by
    simp only [front,List.map_append,mass_append]
    let xs := (singles.toList.map observe).map (restrictRows r)
    have only : ∀ v ∈ xs, Constant v := by
      intro v hv
      obtain ⟨_,hm,rfl⟩ := List.mem_map.mp hv
      obtain ⟨a,hmem,rfl⟩ := List.mem_map.mp hm
      rw [←observe_rename]
      exact constant _ (Finset.mem_toList.mp hmem)
    have sz := mass_constants xs only
    simp only [xs,List.length_map,Finset.length_toList] at sz
    change singles.card ≤ mass xs + _
    rw [sz]
    omega
  omega
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x
  simp [h.mem_erase_iff]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap-1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp =>
    have mem : T ∈ ws.toFinset := he.symm ▸ Finset.mem_singleton_self _
    exact out (List.mem_toFinset.mp mem)
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest=(ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,
        erase_fin hn a]
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he]
      ext j
      by_cases aa : a ∈ U <;> by_cases bb : b ∈ U <;> by_cases ja : j=a <;>
        by_cases jb : j=b <;> simp_all [ka,kb]
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases kb <;> simp [kept,ar,hab]
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h
      exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b::kept ka a (kept kb b rest)).toFinset = _
      simp [ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by
      rw [←List.toFinset_card_of_nodup nd,eq]
      omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def Sep (T : Sig) (width : Nat) (pos negRow : Fin width → Row)
    (asig : Sig → BitVec width × BitVec width) : Prop :=
  (∀ i, bit (pos i) T = true ∧ bit (negRow i) T = false) ∧
  ∀ w i, (asig w).1.getLsbD i.val = bit (pos i) w ∧
    (asig w).2.getLsbD i.val = bit (negRow i) w
def column {n} (oriented : Bool) (s : BitVec n × BitVec n) : BitVec n :=
  if oriented then s.1 &&& ~~~s.2 else s.1 ^^^ s.2
def covered {n} (oriented : Bool) (sig : Sig → BitVec n × BitVec n) : List Sig → BitVec n
  | [] => 0
  | a::ws => column oriented (sig a) ||| covered oriented sig ws
theorem covered_bit {n : Nat} {oriented : Bool} {sig : Sig → BitVec n × BitVec n} {ws : List Sig} {i : Fin n} :
    (covered oriented sig ws).getLsbD i.val = true ↔
    ∃ a ∈ ws, (column oriented (sig a)).getLsbD i.val = true := by
  induction ws with
  | nil => simp [covered]
  | cons a ws ih =>
    simp only [covered,BitVec.getLsbD_or,Bool.or_eq_true,ih,List.mem_cons,exists_eq_or_imp]
theorem cover_sound {u T k S} (h : Live u T k S) {ws : List Sig} (he : ws.toFinset=S)
    {width : Nat} {r s : Fin width → Row} {sig} (correct : Sep T width r s sig)
    (oriented : Bool) (zeroNot : oriented=true → u=false) :
    covered oriented sig ws = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin width := ⟨j,hj⟩
  have yes := (correct.1 i).1
  have no := (correct.1 i).2
  rw [BitVec.getLsbD_allOnes]; simp only [hj,decide_true]
  apply (covered_bit (i:=i)).mpr
  cases oriented with
  | false =>
    obtain ⟨a,ha,hd⟩ := live_row_difference h (show bit (r i) T ≠ bit (s i) T by simp [yes,no])
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,Bool.false_eq_true,ite_false,BitVec.getLsbD_xor,(correct.2 a i).1,(correct.2 a i).2]
    cases hx : bit (r i) a <;> cases hy : bit (s i) a <;> simp_all
  | true =>
    obtain ⟨a,ha,hp,hn⟩ := mono_row_difference h (zeroNot rfl) yes no
    refine ⟨a,List.mem_toFinset.mp (he.symm ▸ ha),?_⟩
    simp only [column,ite_true,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,
      Bool.true_and,(correct.2 a i).1,(correct.2 a i).2,hp,hn,Bool.not_false,Bool.and_self]
theorem cover_required {u T ws k} (h : Live u T k (List.toFinset ws)) {n : Nat} {r s : Fin n → Row} {sig}
    (correct : Sep T n r s sig) :
    covered (!u) sig ws = BitVec.allOnes n := by
  apply cover_sound h rfl correct
  simp
def Slice (u : Bool) (raw : List Sig) (T d : Sig) (L : Nat) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) d = true) ∧
    (∀ a ∈ raw, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe T)) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe T)) → L ≤ p
def masked (d a : Sig) := a &&& d
def availableB (u : Bool) (d : Sig) (pool : List Sig) (a : Sig) :=
  let m := masked d a
  m == zero || m == d || (pool.map (masked d)).any (fun v => v==m) ||
    (u && (let c := masked d (neg a); (pool.map (masked d)).any (fun v => v==c)))
theorem masked_eq {f : Row → Row} {d a b : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = masked d b) :
    restrictRows f (observe a) = restrictRows f (observe b) := by
  funext r
  have h := congrArg (bit (f r)) eq
  change bit (f r) a = bit (f r) b
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using h
theorem masked_zero {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = zero) : restrictRows f (observe a) = fun _ => false := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = false
  rw [bit_zero] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he
theorem masked_one {f : Row → Row} {d a : Sig} (dom : ∀ r, bit (f r) d = true)
    (eq : masked d a = d) : restrictRows f (observe a) = fun _ => true := by
  funext r
  have he := congrArg (bit (f r)) eq
  change bit (f r) a = true
  rw [dom r] at he
  simpa only [bit,masked,BitVec.getLsbD_and,show d.getLsbD (f r).val = true from dom r,
    Bool.and_true] using he
def poolSupply (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (pool : List Sig) :=
  ∀ a ∈ pool, Available u bank (restrictRows f (observe a))
theorem availableB_sound {u} {f : Row → Row} {d a : Sig} {bank pool}
    (dom : ∀ r, bit (f r) d = true) (supplyB : poolSupply u f bank pool)
    (check : availableB u d pool a = true) : Available u bank (restrictRows f (observe a)) := by
  simp only [availableB,List.any_map,Function.comp_def,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at check
  rcases check with ((hz | ho) | ⟨v,hv,he⟩) | ⟨hu,v,hv,he⟩
  · exact Or.inr (Or.inl ⟨false,masked_zero dom hz⟩)
  · exact Or.inr (Or.inl ⟨true,masked_one dom ho⟩)
  · exact masked_eq dom he ▸ supplyB v hv
  · have h := avail_inv hu (masked_eq dom he ▸ supplyB v hv)
    rw [obs_neg] at h
    have e : inv (restrictRows f (inv (observe a))) = restrictRows f (observe a) := by
      funext r
      simp [inv,restrictRows]
    rwa [e] at h
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 0xffffffffffffffff
def xN : Nat → Nat
  | 0 => 0xaaaaaaaaaaaaaaaa
  | 1 => 0xcccccccccccccccc
  | 2 => 0xf0f0f0f0f0f0f0f0
  | 3 => 0xff00ff00ff00ff00
  | 4 => 0xffff0000ffff0000
  | _ => 0xffffffff00000000
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W
  rw [BitVec.getLsbD_ofNat]
  simp [r.isLt]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext
  intro r
  rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0
    exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1
    exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb
    rw [nbeq h0,nbeq h1,nbeq h2,if_neg h0,if_neg h1,if_neg h2]
    change (Nat.xor b (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]
    cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩
    simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp [bin,h0,h1,h2]
theorem W_zero : W 0 = zero := rfl
theorem W_full : W full = one := by
  apply bit_ext
  intro r
  rw [bit_W,bit_one]
  revert r
  decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
abbrev SliceD := Nat × Nat × List Nat
def SliceN (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  Slice u (rootsW R) (W T) (W s.1) s.2.1 ∧ ∀ v ∈ s.2.2, v ∈ R
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2^64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2^64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem BaseP.lt {T R} (h : BaseP T R) : T < 2^64 := h.1
theorem BaseP.plain {T R} (h : BaseP T R) : plainWord (W T) = true := h.2.1
theorem BaseP.nodup {T R} (h : BaseP T R) : (rootsW R).Nodup := h.2.2.1
theorem BaseP.plainR {T R} (h : BaseP T R) : (rootsW R).all plainWord = true := h.2.2.2.1
theorem BaseP.ess {T R} (h : BaseP T R) : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := h.2.2.2.2.1
theorem BaseP.prop {T R} (h : BaseP T R) : proper (W T) := h.2.2.2.2.2
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [←hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]
      simpa using h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0
    simp [plainWord,this]
  · rw [List.all_eq_true]
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by simpa using pr i hi)
    simp [plainWord,this]
  · cases R with
    | nil => simp at hne
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (by simp [rootsW])
      constructor
      · intro hh
        rw [hh,bit_zero,bit_zero] at hd
        exact hd rfl
      · intro hh
        rw [hh,bit_one,bit_one] at hd
        exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K+1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.prop b.plain b.plainR b.ess h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K+1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.nodup,rootsW,List.length_map] at this
  omega
def rowOf : List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v::vs,w,r => rowOf vs (w + ((r % 2) <<< v)) (r / 2)
def sliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) : Bool :=
  vs.all (fun v => R.contains v) &&
  (List.range 64).all (fun r => let q := rowOf vs w r
    Nat.blt q 64 && d.testBit q && (T.testBit q == G.testBit r)) &&
  R.all (fun i => (List.range 64).all (fun r => !((xN i).testBit (rowOf vs w r))) ||
    (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r)) ||
    R'.any (fun j => (List.range 64).all (fun r => (xN i).testBit (rowOf vs w r) == (xN j).testBit r)))
theorem mkSlice {u R T E R' G E' d L vs w} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk R T R' G d vs w = true) : SliceN u R T (d,L,vs) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',List.any_eq_true,Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨hv,hr⟩,hR⟩ := h
  let f : Row → Row := fun r => ⟨rowOf vs w r.val,(hr r.val r.isLt).1.1⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (rowOf vs w r.val) := bit_W _ _
  have obs : restrictRows f (observe (W T)) = observe (W G) := by
    funext r
    change bit (f r) (W T) = bit r (W G)
    rw [fe,bit_W]
    exact (hr r.val r.isLt).2
  refine ⟨⟨f,rootsW R',?_,?_,?_,?_⟩,hv⟩
  · intro r
    rw [fe]
    exact (hr r.val r.isLt).1.2
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rcases hR i hi with (h | h) | ⟨j,hj,h⟩
    · refine Or.inr (Or.inl ⟨false,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · refine Or.inr (Or.inl ⟨true,funext fun r => ?_⟩)
      exact (fe r _).trans (h r.val r.isLt)
    · have e : restrictRows f (observe (W (xN i))) = observe (W (xN j)) := by
        funext r
        exact (fe r _).trans ((h r.val r.isLt).trans (bit_W r _).symm)
      rw [e]
      exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj))
  · rw [obs]
    exact observe_proper b'.prop
  · rw [obs]
    exact hL
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d ||
    bif u then
      let dm := Nat.xor d m
      P.any (fun x => Nat.beq x m || Nat.beq x dm)
    else P.any (Nat.beq m)
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v::l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c::cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop :=
  ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) :
    RF f (Nat.land v d) = RF f v := by
  funext r
  have h := dom r
  rw [bit_W] at h
  rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by
  funext r
  rw [rf_apply]
  exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by
  funext r
  exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) :
    RF f (Nat.xor d m) = inv (RF f m) := by
  funext r
  have h := dom r
  rw [bit_W] at h
  change RF f (Nat.xor d m) r = !(RF f m r)
  rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [←rf_land dom v]
      rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]
        exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
        exact ⟨true,rfl⟩
    rw [cost,if_pos c]
    exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  unfold av at h
  simp only [Bool.or_eq_true] at h
  rw [←rf_land dom v]
  rcases h with (h | h) | h
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]
    exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]
    exact Or.inr (Or.inl ⟨true,rfl⟩)
  · cases u
    · rw [Bool.cond_false] at h
      obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
      rw [Nat.eq_of_beq_eq_true he]
      exact hP x hx
    · rw [Bool.cond_true] at h
      obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
      simp only [Bool.or_eq_true] at he
      rcases he with he | he
      · rw [←Nat.eq_of_beq_eq_true he]
        exact hP x hx
      · have e := hP x hx
        rw [Nat.eq_of_beq_eq_true he, rf_xor dom] at e
        have e' := avail_inv rfl e
        rwa [inv_inv'] at e'
theorem rf_nb (f : Row → Row) (o a b : Nat) : RF f (nb o a b) = comb o (RF f a) (RF f b) := by
  unfold RF
  rw [W_nb,obs_bin,restrict_comb]
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p+1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧
      ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by
    unfold RF
    rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]
  exact Or.inl (by simp)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p+cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p+1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,?_⟩
        intro v hv
        rw [cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]
          exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p+(cs.length+1) = p+1+cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def keepB (u : Bool) (d : Nat) (P : List Nat) (ka : Bool) (a : Nat) : Bool := bif ka then av u d P a else true
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  rest.all (av u c.1 c.2.2.2) && keepB u c.1 c.2.2.2 ka a && keepB u c.1 c.2.2.2 kb b &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b))))
  else av u c.1 c.2.2.2 a && av u c.1 c.2.2.2 b &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add (sumc c.1 rest) (cn c.1 z)) (Nat.add (keepC c.1 ka a) (keepC c.1 kb b)))))
def same (u : Bool) (p : Nat × Nat) (v : Nat) : Bool :=
  bif u then Nat.testBit v p.1 == Nat.testBit v p.2 else !(Nat.testBit v p.1) || Nat.testBit v p.2
def sepEval (u : Bool) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (p : Nat × Nat) : Bool :=
  same u p z && (!ka || same u p a) && (!kb || same u p b) && rest.all (same u p)
def sepOK (T : Nat) (p : Nat × Nat) : Bool := Nat.blt p.1 64 && Nat.blt p.2 64 && T.testBit p.1 && !(T.testBit p.2)
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig :=
  W z :: kept ka (W a) (kept kb (W b) (rest.map W))
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => simp [sumc]
  | cons v l ih =>
    rw [List.map_cons,mass_cons]
    exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp [keepC,kept]
  · rw [kept,if_pos rfl,mass_cons]
    exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp [kidW,kept,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  simp only [cutEval,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
      k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
    cases hz : av u c.1 c.2.2.2 (nb o a b)
    · rw [hz,cond_false,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq] at h4
      obtain ⟨next,n1,n2,n3,_⟩ := pay_nb o a b ho hr hP (av_ok dom hP h4.1.1) (av_ok dom hP h4.1.2)
      refine ⟨_,next,n1,n2,n3,?_⟩
      have := h4.2
      exact this
    · rw [hz,cond_true,Nat.blt_eq] at h4
      exact ⟨_,bank,hr,hP,av_ok dom hP hz,h4⟩
  obtain ⟨q,bank',r1,r2,r3,r4⟩ := key
  intro k' hk run
  have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
    rw [kid_map]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r3
    have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
      intro v hv
      cases kb
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
        exact av_ok dom r2 (h1 x hx)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact av_ok dom r2 h3
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
          exact av_ok dom r2 (h1 x hx)
    cases ka
    · exact kb' v hv
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact av_ok dom r2 h2
      · exact kb' v hv
  have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
  rw [kid_map,mass_cons] at bound
  have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
  have m2 := mass_keep dom kb b (rest.map (RF f))
  have m3 := sumc_ok dom rest
  have m4 := cn_ok dom (nb o a b)
  omega
theorem kid_mem {rest : List Nat} {a b z : Nat} {ka kb : Bool} {v : Sig} (hv : v ∈ kidW rest a b z ka kb) :
    ∃ x, v = W x ∧ (x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest) := by
  rcases List.mem_cons.mp hv with rfl | hv
  · exact ⟨z,rfl,Or.inl rfl⟩
  have low : ∀ v ∈ kept kb (W b) (rest.map W), ∃ x, v = W x ∧ ((kb = true ∧ x = b) ∨ x ∈ rest) := by
    intro v hv
    cases kb
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
      exact ⟨x,e.symm,Or.inr hx⟩
    · rcases List.mem_cons.mp hv with e | hv
      · exact ⟨b,e,Or.inl ⟨rfl,rfl⟩⟩
      · obtain ⟨x,hx,e⟩ := List.mem_map.mp hv
        exact ⟨x,e.symm,Or.inr hx⟩
  cases ka
  · obtain ⟨x,h1,h2⟩ := low v hv
    exact ⟨x,h1,Or.inr (Or.inr h2)⟩
  · rcases List.mem_cons.mp hv with e | hv
    · exact ⟨a,e,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · obtain ⟨x,h1,h2⟩ := low v hv
      exact ⟨x,h1,Or.inr (Or.inr h2)⟩
theorem sep_sound {u T k rest a b o ka kb p} (hT : sepOK T p = true)
    (h : sepEval u rest a b (nb o a b) ka kb p = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  simp only [sepOK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨p1,p2⟩,t1⟩,t2⟩ := hT
  simp only [sepEval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have all : ∀ v ∈ kidW rest a b (nb o a b) ka kb, ∃ x, v = W x ∧ same u p x = true := by
    intro v hv
    obtain ⟨x,rfl,hx⟩ := kid_mem hv
    refine ⟨x,rfl,?_⟩
    rcases hx with rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩ | hx
    · exact h1
    · subst q; exact h2.resolve_left (by simp)
    · subst q; exact h3.resolve_left (by simp)
    · exact h4 x hx
  intro k' _ run
  cases u
  · obtain ⟨v,hv,hp,hn⟩ := mono_row_difference run rfl (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t2)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    rw [bit_W] at hp hn
    simp only [same,cond_false,Bool.or_eq_true,Bool.not_eq_true'] at hx
    rcases hx with hx | hx
    · rw [hx] at hp; exact Bool.noConfusion hp
    · rw [hx] at hn; exact Bool.noConfusion hn
  · obtain ⟨v,hv,hne⟩ := live_row_difference run (r:=⟨p.1,p1⟩) (s:=⟨p.2,p2⟩) (by rw [bit_W,bit_W,t1,t2]; simp)
    obtain ⟨x,rfl,hx⟩ := all v (List.mem_toFinset.mp hv)
    apply hne
    rw [bit_W,bit_W]
    simpa only [same,cond_true,beq_iff_eq] using hx
def posOK (T : Nat) (pm : Nat × Nat) : Bool :=
  Nat.blt pm.1 64 && T.testBit pm.1 && Nat.beq pm.2 (Nat.shiftLeft 1 pm.1)
theorem testBit_land_shl1 (w p : Nat) : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0 = !(w.testBit p) := by
  have hsh : ∀ k, (Nat.shiftLeft 1 p).testBit k = decide (k = p) := by
    intro k
    have hs : (Nat.shiftLeft 1 p).testBit k = (decide (p ≤ k) && (1 : Nat).testBit (k - p)) := Nat.testBit_shiftLeft ..
    rw [hs]
    by_cases h : p ≤ k
    · simp only [h, decide_true, Bool.true_and]
      cases hk : k - p with
      | zero => simp [show k = p by omega]
      | succ m =>
        have hne : k ≠ p := by omega
        simp only [hne, decide_false]
        have : (1 : Nat) < 2 ^ (m + 1) := by
          have : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
          omega
        exact Nat.testBit_lt_two_pow this
    · have hne : k ≠ p := by omega
      simp [h, hne]
  cases hw : w.testBit p
  · suffices h0 : Nat.land w (Nat.shiftLeft 1 p) = 0 by rw [h0]; rfl
    apply Nat.eq_of_testBit_eq; intro k
    rw [tb_land, hsh, Nat.zero_testBit]
    by_cases hk : k = p
    · subst hk; simp [hw]
    · simp [hk]
  · suffices hne : Nat.land w (Nat.shiftLeft 1 p) ≠ 0 by
      cases he : Nat.beq (Nat.land w (Nat.shiftLeft 1 p)) 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true he) hne
    intro h0
    have := congrArg (fun x => x.testBit p) h0
    simp [tb_land, hsh, hw] at this
def sepStep (u : Bool) (pm acc w : Nat) : Nat :=
  bif u then Nat.land acc (bif Nat.beq (Nat.land w pm) 0 then Nat.xor full w else w)
  else bif Nat.beq (Nat.land w pm) 0 then acc else Nat.land acc w
def sepFold (u : Bool) (pm acc : Nat) : List Nat → Nat
  | [] => acc
  | w :: ws => bif Nat.beq acc 0 then 0 else sepFold u pm (sepStep u pm acc w) ws
def sepMask (u : Bool) (T : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (pm : Nat) : Nat :=
  let m0 := sepStep u pm (Nat.xor full T) z
  let m1 := bif ka then sepStep u pm m0 a else m0
  let m2 := bif kb then sepStep u pm m1 b else m1
  sepFold u pm m2 rest
def sepAuto (u : Bool) (T : Nat) (posRows : List (Nat × Nat)) (rest : List Nat) (a b z : Nat) (ka kb : Bool) : Bool :=
  posRows.any fun pm => !(Nat.beq (sepMask u T rest a b z ka kb pm.2) 0)
theorem full_testBit (n : Nat) : full.testBit n = decide (n < 64) := by
  by_cases h : n < 64
  · have : ∀ r : Fin 64, full.testBit r.val = true := by decide +kernel
    simp [h, this ⟨n, h⟩]
  · have hlt : full < 2 ^ 64 := by decide
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt h)))
    simp [h, this]
theorem sepStep_bit {p acc w n : Nat} {ub : Bool} (hn : n < 64)
    (h : (sepStep ub (Nat.shiftLeft 1 p) acc w).testBit n = true) : acc.testBit n = true ∧ same ub (p, n) w = true := by
  unfold sepStep at h
  rw [testBit_land_shl1] at h
  cases ub
  · simp only [Bool.cond_false] at h
    cases hw : w.testBit p
    · rw [hw, Bool.not_false, Bool.cond_true] at h
      exact ⟨h, by simp [same, hw]⟩
    · rw [hw, Bool.not_true, Bool.cond_false, tb_land, Bool.and_eq_true] at h
      exact ⟨h.1, by simp [same, h.2]⟩
  · simp only [Bool.cond_true, tb_land, Bool.and_eq_true] at h
    refine ⟨h.1, ?_⟩
    cases hw : w.testBit p
    · rw [hw, Bool.not_false, Bool.cond_true, tb_xor, full_testBit, decide_eq_true hn, Bool.true_xor, Bool.not_eq_true'] at h
      simp [same, hw, h.2]
    · rw [hw, Bool.not_true, Bool.cond_false] at h
      simp [same, hw, h.2]
theorem sepStep_le {ub : Bool} {pm acc w : Nat} (ha : acc < 2 ^ 64) : sepStep ub pm acc w < 2 ^ 64 := by
  unfold sepStep
  cases ub
  · cases Nat.beq (Nat.land w pm) 0
    · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
    · exact ha
  · exact Nat.lt_of_le_of_lt Nat.and_le_left ha
theorem sepFold_lt {ub : Bool} {pm : Nat} (l : List Nat) (acc : Nat) (ha : acc < 2 ^ 64) :
    sepFold ub pm acc l < 2 ^ 64 := by
  induction l generalizing acc with
  | nil => exact ha
  | cons w l ih =>
    unfold sepFold
    cases Nat.beq acc 0
    · exact ih _ (sepStep_le ha)
    · exact Nat.two_pow_pos 64
theorem sepFold_bit {ub : Bool} {p n : Nat} (hn : n < 64) (l : List Nat) (acc : Nat)
    (h : (sepFold ub (Nat.shiftLeft 1 p) acc l).testBit n = true) :
    acc.testBit n = true ∧ l.all (same ub (p, n)) = true := by
  induction l generalizing acc with
  | nil => exact ⟨h, rfl⟩
  | cons w l ih =>
    unfold sepFold at h
    cases hz : Nat.beq acc 0
    · rw [hz, Bool.cond_false] at h
      obtain ⟨h1, h2⟩ := ih _ h
      obtain ⟨ha, hw⟩ := sepStep_bit hn h1
      exact ⟨ha, by simp [hw, h2]⟩
    · rw [hz, Bool.cond_true, Nat.zero_testBit] at h
      exact Bool.noConfusion h
theorem sepAuto_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 64)
    (hpos : posRows.all (posOK T) = true)
    (h : sepAuto u T posRows rest a b (nb o a b) ka kb = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨⟨p, pm⟩, hp, hne⟩ := List.any_eq_true.mp h
  have hp' := List.all_eq_true.mp hpos (p, pm) hp
  simp only [posOK, Bool.and_eq_true, Nat.blt_eq] at hp'
  obtain ⟨⟨hp1, hp2⟩, hpm⟩ := hp'
  have hpm_eq : pm = Nat.shiftLeft 1 p := Nat.eq_of_beq_eq_true hpm
  subst hpm_eq
  have hnz : sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p) ≠ 0 := by
    intro hz; rw [hz, Nat.beq_refl] at hne; exact Bool.noConfusion hne
  have hex : ∃ n, (sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p)).testBit n = true := by
    by_contra hnone
    apply hnz
    apply Nat.eq_of_testBit_eq; intro n
    rw [Nat.zero_testBit]
    cases hb : (sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p)).testBit n
    · rfl
    · exact False.elim (hnone ⟨n, hb⟩)
  obtain ⟨n, hn_bit⟩ := hex
  have hlt_m : sepMask u T rest a b (nb o a b) ka kb (Nat.shiftLeft 1 p) < 2 ^ 64 := by
    unfold sepMask
    have h0 : Nat.xor full T < 2 ^ 64 := Nat.xor_lt_two_pow (by decide) hTlt
    let m0 := sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)
    have h1 : m0 < 2 ^ 64 := sepStep_le h0
    let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p) m0 a else m0
    have h2 : m1 < 2 ^ 64 := by cases ka <;> [exact h1; exact sepStep_le h1]
    let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p) m1 b else m1
    have h3 : m2 < 2 ^ 64 := by cases kb <;> [exact h2; exact sepStep_le h2]
    exact sepFold_lt rest m2 h3
  have hn64 : n < 64 := by
    by_contra hge
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
    rw [this] at hn_bit; exact Bool.noConfusion hn_bit
  unfold sepMask at hn_bit
  obtain ⟨hm2, hrest⟩ := sepFold_bit hn64 rest _ hn_bit
  have ⟨hm1, hb_ok⟩ : (bif ka then sepStep u (Nat.shiftLeft 1 p) (sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)) a else sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)).testBit n = true ∧ (!kb || same u (p, n) b) = true := by
    cases kb
    · exact ⟨hm2, by simp⟩
    · obtain ⟨h1, h2⟩ := sepStep_bit hn64 hm2; exact ⟨h1, by simp [h2]⟩
  have ⟨hm0, ha_ok⟩ : (sepStep u (Nat.shiftLeft 1 p) (Nat.xor full T) (nb o a b)).testBit n = true ∧ (!ka || same u (p, n) a) = true := by
    cases ka
    · exact ⟨hm1, by simp⟩
    · obtain ⟨h1, h2⟩ := sepStep_bit hn64 hm1; exact ⟨h1, by simp [h2]⟩
  obtain ⟨hxt, hz_ok⟩ := sepStep_bit hn64 hm0
  rw [tb_xor, full_testBit, decide_eq_true hn64, Bool.true_xor, Bool.not_eq_true'] at hxt
  have hsepOK : sepOK T (p, n) = true := by simp [sepOK, Nat.blt_eq, hp1, hn64, hp2, hxt]
  have hsepEv : sepEval u rest a b (nb o a b) ka kb (p, n) = true := by
    simp [sepEval, hz_ok, ha_ok, hb_ok, hrest]
  exact sep_sound hsepOK hsepEv
def sepPair (u : Bool) (T : Nat) (posRows : List (Nat × Nat)) (rest : List Nat) : List (Nat × Nat × Nat) :=
  posRows.filterMap fun pm =>
    let m := sepFold u pm.2 (Nat.xor full T) rest
    bif Nat.beq m 0 then none else some (pm.1, pm.2, m)
def sepFast (u : Bool) (pm m a b z : Nat) (ka kb : Bool) : Bool :=
  let m0 := sepStep u pm m z
  bif Nat.beq m0 0 then false else
    let m1 := bif ka then sepStep u pm m0 a else m0
    bif Nat.beq m1 0 then false else
      let m2 := bif kb then sepStep u pm m1 b else m1
      !(Nat.beq m2 0)
theorem sepFast_sound {u T posRows k rest a b o ka kb} (hTlt : T < 2 ^ 64)
    (hpos : posRows.all (posOK T) = true)
    (h : (sepPair u T posRows rest).any (fun r => sepFast u r.2.1 r.2.2 a b (nb o a b) ka kb) = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨⟨p, pm, m⟩, hmem, hf⟩ := List.any_eq_true.mp h
  simp only [sepPair, List.mem_filterMap] at hmem
  obtain ⟨⟨p', pm'⟩, hp', hfm⟩ := hmem
  cases hm0 : Nat.beq (sepFold u pm' (Nat.xor full T) rest) 0
  · rw [hm0, Bool.cond_false] at hfm
    have heq := Option.some.inj hfm
    have hp_eq : p' = p := (Prod.mk.inj heq).1
    have hpm_eq1 : pm' = pm := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hm_eq : sepFold u pm' (Nat.xor full T) rest = m := (Prod.mk.inj (Prod.mk.inj heq).2).2
    subst hp_eq; subst hpm_eq1; subst hm_eq
    have hp_ok := List.all_eq_true.mp hpos (p', pm') hp'
    simp only [posOK, Bool.and_eq_true, Nat.blt_eq] at hp_ok
    obtain ⟨⟨hp1, hp2⟩, hpm_eq⟩ := hp_ok
    have hpm_sh := Nat.eq_of_beq_eq_true hpm_eq
    subst hpm_sh
    dsimp only [sepFast] at hf
    cases h0z : Nat.beq (sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) 0
    · rw [h0z, Bool.cond_false] at hf
      cases h1z : Nat.beq (bif ka then sepStep u (Nat.shiftLeft 1 p') (sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) a else sepStep u (Nat.shiftLeft 1 p') (sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest) (nb o a b)) 0
      · rw [h1z, Bool.cond_false] at hf
        let mBase := sepFold u (Nat.shiftLeft 1 p') (Nat.xor full T) rest
        let m0 := sepStep u (Nat.shiftLeft 1 p') mBase (nb o a b)
        let m1 := bif ka then sepStep u (Nat.shiftLeft 1 p') m0 a else m0
        let m2 := bif kb then sepStep u (Nat.shiftLeft 1 p') m1 b else m1
        have hnz : m2 ≠ 0 := by intro hz; change !(Nat.beq m2 0) = true at hf; rw [hz, Nat.beq_refl] at hf; exact Bool.noConfusion hf
        have hex : ∃ n, m2.testBit n = true := by
          by_contra hnone; apply hnz; apply Nat.eq_of_testBit_eq; intro n
          rw [Nat.zero_testBit]
          cases hb : m2.testBit n
          · rfl
          · exact False.elim (hnone ⟨n, hb⟩)
        obtain ⟨n, hn_bit⟩ := hex
        have hlt_m : m2 < 2 ^ 64 := by
          have hb0 : Nat.xor full T < 2 ^ 64 := Nat.xor_lt_two_pow (by decide) hTlt
          have hb1 : mBase < 2 ^ 64 := sepFold_lt rest _ hb0
          have hb2 : m0 < 2 ^ 64 := sepStep_le hb1
          have hb3 : m1 < 2 ^ 64 := by cases ka <;> [exact hb2; exact sepStep_le hb2]
          cases kb <;> [exact hb3; exact sepStep_le hb3]
        have hn128 : n < 64 := by
          by_contra hge
          have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_m (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)))
          rw [this] at hn_bit; exact Bool.noConfusion hn_bit
        have ⟨hm1, hb_ok⟩ : m1.testBit n = true ∧ (!kb || same u (p', n) b) = true := by
          cases kb
          · exact ⟨hn_bit, by simp⟩
          · obtain ⟨h1, h2⟩ := sepStep_bit hn128 hn_bit; exact ⟨h1, by simp [h2]⟩
        have ⟨hm0, ha_ok⟩ : m0.testBit n = true ∧ (!ka || same u (p', n) a) = true := by
          cases ka
          · exact ⟨hm1, by simp⟩
          · obtain ⟨h1, h2⟩ := sepStep_bit hn128 hm1; exact ⟨h1, by simp [h2]⟩
        obtain ⟨hmB, hz_ok⟩ := sepStep_bit hn128 hm0
        obtain ⟨hxt, hrest⟩ := sepFold_bit hn128 rest _ hmB
        rw [tb_xor, full_testBit, decide_eq_true hn128, Bool.true_xor, Bool.not_eq_true'] at hxt
        have hsepOK : sepOK T (p', n) = true := by simp [sepOK, Nat.blt_eq, hp1, hn128, hp2, hxt]
        have hsepEv : sepEval u rest a b (nb o a b) ka kb (p', n) = true := by
          simp [sepEval, hz_ok, ha_ok, hb_ok, hrest]
        exact sep_sound hsepOK hsepEv
      · rw [h1z, Bool.cond_true] at hf; cases hf
    · rw [h0z, Bool.cond_true] at hf; cases hf
  · rw [hm0, Bool.cond_true] at hfm; cases hfm
abbrev PCutV := CutV × Nat × Bool × Bool × Nat × Nat
def prepCuts (u : Bool) (shCuts : List CutV) (rest : List Nat) (a b : Nat) : List PCutV :=
  shCuts.filterMap fun c =>
    bif rest.all (av u c.1 c.2.2.2) then
      some (c, sumc c.1 rest, av u c.1 c.2.2.2 a, av u c.1 c.2.2.2 b, cn c.1 a, cn c.1 b)
    else none
def pCutEval (u : Bool) (k z : Nat) (ka kb : Bool) (pc : PCutV) : Bool :=
  let c := pc.1
  let sr := pc.2.1
  let ava := pc.2.2.1
  let avb := pc.2.2.2.1
  let ca := pc.2.2.2.2.1
  let cb := pc.2.2.2.2.2
  (!ka || ava) && (!kb || avb) &&
  (bif av u c.1 c.2.2.2 z then
    Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 (Nat.add (Nat.add sr (cn c.1 z)) (Nat.add (bif ka then ca else 0) (bif kb then cb else 0))))
  else ava && avb &&
    Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 (Nat.add (Nat.add sr (cn c.1 z)) (Nat.add (bif ka then ca else 0) (bif kb then cb else 0)))))
theorem pCutEval_sound {u k rest a b z ka kb} {shCuts : List CutV}
    (h : (prepCuts u shCuts rest a b).any (pCutEval u k z ka kb) = true) :
    ∃ c ∈ shCuts, cutEval u k rest a b z ka kb c = true := by
  obtain ⟨pc, hmem, hpe⟩ := List.any_eq_true.mp h
  simp only [prepCuts, List.mem_filterMap] at hmem
  obtain ⟨c, hc, hfm⟩ := hmem
  cases hall : rest.all (av u c.1 c.2.2.2)
  · rw [hall, Bool.cond_false] at hfm; cases hfm
  · rw [hall, Bool.cond_true] at hfm
    have heq := Option.some.inj hfm
    subst heq
    refine ⟨c, hc, ?_⟩
    unfold cutEval
    rw [hall, Bool.true_and]
    dsimp only [pCutEval] at hpe
    have hka : keepB u c.1 c.2.2.2 ka a = (!ka || av u c.1 c.2.2.2 a) := by cases ka <;> rfl
    have hkb : keepB u c.1 c.2.2.2 kb b = (!kb || av u c.1 c.2.2.2 b) := by cases kb <;> rfl
    have hca : keepC c.1 ka a = (bif ka then cn c.1 a else 0) := by cases ka <;> rfl
    have hcb : keepC c.1 kb b = (bif kb then cn c.1 b else 0) := by cases kb <;> rfl
    rw [hka, hkb, hca, hcb]
    exact hpe
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩
    exact ⟨by simp,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩
    rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩
    exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d=0 ∨ d=1) (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d=0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n
    split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩
      rw [show v = z from e] at hv
      exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
      · cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [←H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [←H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h : d=0
      · rw [if_pos h] at e2 ⊢
        exact e2
      · rw [if_neg h] at e1 ⊢
        exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card=k+1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,_⟩ := run
    exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight
      omega
    have hb : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight le1
      omega
    have eq : (insert (bin d a b) U).card=k+1 := by
      rw [Finset.card_insert_of_notMem fresh]
      omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d=0 ∨ d=1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
def findW (l : List Nat) (p n : Nat) : Nat := (l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n))).getD 0
def kwOK (T : Nat) (q : KwD) : Bool :=
  T.testBit q.1 && T.testBit q.2.2.2.1 && T.testBit q.2.2.2.2.2 && !(T.testBit q.2.1) && !(T.testBit q.2.2.1) && !(T.testBit q.2.2.2.2.1)
def kwList (l : List Nat) (q : KwD) : Bool :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
  (bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then !(Nat.testBit a q.1 && !(Nat.testBit a q.2.1))
   else only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv
    exact hv
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k+1) (lt : ∀ x ∈ l, x < 2^64) (q : KwD)
    (hT : kwOK T q = true) (h : kwList l q = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,Bool.and_eq_true,Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  simp only [kwList,Bool.and_eq_true] at h
  obtain ⟨⟨h1,h2⟩,h3⟩ := h
  obtain ⟨hp,hna,o1⟩ := only_own H h1 t1 t5
  obtain ⟨hpa,hn,o2⟩ := only_own H h2 t2 t4
  have own := H.rect o1 o2
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,cond_false] at h3
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h3
    obtain ⟨⟨h4,h5⟩,h6⟩ := h3
    obtain ⟨_,hnb,o3⟩ := only_own H h4 t1 t6
    obtain ⟨hpb,_,o4⟩ := only_own H h5 t3 t4
    have own' := H.rect o3 o4
    have ee := H.unique own own'
    have mem : ∀ {a : Nat}, W a ∈ (l.map W).toFinset → ∃ x ∈ l, W x = W a := by
      intro a ha
      obtain ⟨x,hx,e⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact ⟨x,hx,e⟩
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n
      unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have := W_inj (fw _ _) (fw _ _) ee
    rw [this,Nat.beq_refl] at h6
    exact Bool.noConfusion h6
  · rw [hc,cond_true] at h3
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at h3
    exact Bool.noConfusion h3
def KWIndep (S : Finset Sig) (T : Sig) (P : Finset Sig) : Prop :=
  ∃ own : Sig → Row → Row → Prop,
    (∀ v p n, own v p n → v ∈ P ∧ bit p v = true ∧ bit n v = false) ∧
    (∀ v w p n, own v p n → own w p n → v = w) ∧
    (∀ v p n p' n', own v p n → own v p' n' → own v p n') ∧
    (∀ v ∈ P, ∀ p n, bit p T = true → bit n T = false →
      bit p v = true → bit n v = false →
      (∀ u ∈ S, u ≠ v → ¬(bit p u = true ∧ bit n u = false)) → own v p n)
def KWCover (m : Nat) (S : Finset Sig) (T : Sig) : Prop :=
  ∃ col : Sig → Fin m, ∀ c : Fin m, KWIndep S T (S.filter fun v => col v = c)
theorem kwIndep_singleton (S : Finset Sig) (T a : Sig) : KWIndep S T {a} := by
  refine ⟨fun v p n => v = a ∧ bit p a = true ∧ bit n a = false, ?_, ?_, ?_, ?_⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨by simp, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn'⟩; exact ⟨rfl, hp, hn'⟩
  · intro v hv p n _ _ hp hn _; rw [Finset.mem_singleton.mp hv] at *; exact ⟨rfl, hp, hn⟩
private lemma mono_bin_no_sep {d : Nat} (d01 : d = 0 ∨ d = 1) {a b : Sig} {p n : Row}
    (ha : ¬(bit p a = true ∧ bit n a = false)) (hb : ¬(bit p b = true ∧ bit n b = false)) :
    ¬(bit p (bin d a b) = true ∧ bit n (bin d a b) = false) := by
  rw [bit_bin, bit_bin]
  rcases d01 with rfl | rfl <;>
    cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;> simp_all
private lemma kwIndep_drop {T a b : Sig} {U P : Finset Sig} {d : Nat} (d01 : d = 0 ∨ d = 1)
    (haP : a ∉ P) (hbP : b ∉ P)
    (h : KWIndep (insert (bin d a b) U) T P) :
    KWIndep (insert a (insert b U)) T P := by
  obtain ⟨own, hval, huniq, hrect, hcov⟩ := h
  refine ⟨own, hval, huniq, hrect, ?_⟩
  intro v hv p n hpT hnT hpv hnv honly
  apply hcov v hv p n hpT hnT hpv hnv
  intro u hu huv
  rcases Finset.mem_insert.mp hu with rfl | huU
  · apply mono_bin_no_sep d01
    · exact honly a (by simp) (fun h => haP (h ▸ hv))
    · exact honly b (by simp) (fun h => hbP (h ▸ hv))
  · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
private lemma kwIndep_subset {S P Q : Finset Sig} {T : Sig} (hQP : Q ⊆ P) (h : KWIndep S T P) : KWIndep S T Q := by
  obtain ⟨own, hval, huniq, hrect, hcov⟩ := h
  refine ⟨fun v p n => v ∈ Q ∧ own v p n, ?_, ?_, ?_, ?_⟩
  · rintro v p n ⟨hvQ, ho⟩; exact ⟨hvQ, (hval v p n ho).2⟩
  · rintro v w p n ⟨_, ho1⟩ ⟨_, ho2⟩; exact huniq v w p n ho1 ho2
  · rintro v p n p' n' ⟨hvQ, ho1⟩ ⟨_, ho2⟩; exact ⟨hvQ, hrect v p n p' n' ho1 ho2⟩
  · intro v hvQ p n hpT hnT hpv hnv honly; exact ⟨hvQ, hcov v (hQP hvQ) p n hpT hnT hpv hnv honly⟩
private lemma kwIndep_fork2 {T a b : Sig} {U P' : Finset Sig} {d k : Nat} (d01 : d = 0 ∨ d = 1)
    (hab : a ≠ b) (haU : a ∉ U) (hbU : b ∉ U)
    (hP' : P' ⊆ insert (bin d a b) U) (hzP' : bin d a b ∈ P')
    (tail : Live false T k (insert (bin d a b) U))
    (h : KWIndep (insert (bin d a b) U) T P') :
    KWIndep (insert a (insert b U)) T (insert a (insert b (P'.erase (bin d a b)))) := by
  classical
  obtain ⟨own', hval', huniq', hrect', hcov'⟩ := h
  have hPU : P'.erase (bin d a b) ⊆ U := by
    intro v hv; obtain ⟨hnz, hvP⟩ := Finset.mem_erase.mp hv
    exact (Finset.mem_insert.mp (hP' hvP)).resolve_left hnz
  let pick : Row → Row → Sig := fun p n => if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)
  have pick_not : ∀ p n, pick p n ∉ P'.erase (bin d a b) := by
    intro p n hm; have := hPU hm; simp only [pick] at this
    split at this <;> split at this <;> contradiction
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v ∈ P'.erase (bin d a b) ∧ own' v p n) ∨ (own' (bin d a b) p n ∧ v = pick p n)
  refine ⟨own, ?_, ?_, ?_, ?_⟩
  · intro v p n ho
    rcases ho with ⟨hv, ho⟩ | ⟨ho, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), (hval' v p n ho).2⟩
    · obtain ⟨_, hpz, hnz⟩ := hval' (bin d a b) p n ho
      rw [bit_bin] at hpz hnz
      refine ⟨by simp only [pick]; split <;> split <;> simp, ?_⟩
      simp only [pick]
      rcases d01 with rfl | rfl <;>
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
        simp [pa, na, pb, nb'] at hpz hnz ⊢
  · intro v w p n h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, rfl⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, rfl⟩
    · exact huniq' v w p n ho1 ho2
    · exact absurd (huniq' v (bin d a b) p n ho1 ho2 ▸ hv) (Finset.notMem_erase (bin d a b) P')
    · exact absurd (huniq' (bin d a b) w p n ho1 ho2 ▸ hw) (Finset.notMem_erase (bin d a b) P')
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, e1⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, e2⟩
    · exact Or.inl ⟨hv, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hv) (pick_not p' n')
    · exact absurd (e1 ▸ hw) (pick_not p n)
    · refine Or.inr ⟨hrect' (bin d a b) p n p' n' ho1 ho2, ?_⟩
      simp only [pick] at e1 e2 ⊢
      by_cases hd0 : d = 0
      · rw [if_pos hd0] at e2 ⊢; exact e2
      · rw [if_neg hd0] at e1 ⊢; exact e1
  · intro v hv p n hpT hnT hpv hnv honly
    rcases Finset.mem_insert.mp hv with hva | hv1
    · subst v; have hnoU : ∀ u ∈ U, ¬(bit p u = true ∧ bit n u = false) := fun u hu =>
        honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h => haU (h ▸ hu))
      obtain ⟨w, hw, hpw, hnw⟩ := mono_row_difference tail rfl hpT hnT
      have hwz : w = bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu => hnoU w hu ⟨hpw, hnw⟩)
      subst hwz
      have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
        (fun u hu huz => hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
      refine Or.inr ⟨hoz, ?_⟩
      simp only [pick]; rcases d01 with rfl | rfl <;> simp [hpv, hnv]
    · rcases Finset.mem_insert.mp hv1 with hvb | hv2
      · subst v; have hnoU : ∀ u ∈ U, ¬(bit p u = true ∧ bit n u = false) := fun u hu =>
          honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h => hbU (h ▸ hu))
        have hnoa : ¬(bit p a = true ∧ bit n a = false) := honly a (by simp) hab
        obtain ⟨w, hw, hpw, hnw⟩ := mono_row_difference tail rfl hpT hnT
        have hwz : w = bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu => hnoU w hu ⟨hpw, hnw⟩)
        subst hwz
        have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
          (fun u hu huz => hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
        refine Or.inr ⟨hoz, ?_⟩
        rw [bit_bin] at hpw hnw
        simp only [pick]
        rcases d01 with rfl | rfl <;>
          cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa, na, pb, nb'] at hpw hnw hnoa ⊢
      · refine Or.inl ⟨hv2, ?_⟩
        have hvU : v ∈ U := hPU hv2
        apply hcov' v (Finset.mem_of_mem_erase hv2) p n hpT hnT hpv hnv
        intro u hu huv
        rcases Finset.mem_insert.mp hu with rfl | huU
        · exact mono_bin_no_sep d01 (honly a (by simp) (fun h => haU (h ▸ hvU))) (honly b (by simp) (fun h => hbU (h ▸ hvU)))
        · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
private lemma kwIndep_fork1 {T a b : Sig} {U P' : Finset Sig} {d k : Nat} (d01 : d = 0 ∨ d = 1)
    (hab : a ≠ b) (hbU : b ∉ U)
    (hP' : P' ⊆ insert (bin d a b) U) (hzP' : bin d a b ∈ P')
    (tail : Live false T k (insert (bin d a b) U))
    (h : KWIndep (insert (bin d a b) U) T P') :
    KWIndep (insert a (insert b U)) T (insert b ((P'.erase (bin d a b)).erase a)) := by
  classical
  obtain ⟨own', hval', huniq', hrect', hcov'⟩ := h
  let Q := (P'.erase (bin d a b)).erase a
  have hQU : Q ⊆ U := by
    intro v hv
    obtain ⟨hnz, hvP⟩ := Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)
    exact (Finset.mem_insert.mp (hP' hvP)).resolve_left hnz
  have hbQ : b ∉ Q := fun hb => hbU (hQU hb)
  let pickB : Row → Row → Prop := fun p n => if d = 0 then bit n a = true else bit p a = false
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v ∈ Q ∧ own' v p n) ∨ (own' (bin d a b) p n ∧ v = b ∧ pickB p n)
  refine ⟨own, ?_, ?_, ?_, ?_⟩
  · intro v p n ho
    rcases ho with ⟨hv, ho⟩ | ⟨ho, hveq, hpb⟩
    · exact ⟨Finset.mem_insert_of_mem hv, (hval' v p n ho).2⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' (bin d a b) p n ho
      rw [bit_bin] at hpz hnz
      refine ⟨Finset.mem_insert_self _ _, ?_⟩
      simp only [pickB] at hpb
      rcases d01 with h0 | h1
      · rw [h0] at hpz hnz hpb
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa, na, pb, nb'] at hpz hnz hpb ⊢
      · rw [h1] at hpz hnz hpb
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
          simp [pa, na, pb, nb'] at hpz hnz hpb ⊢
  · intro v w p n h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, hv, _⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, hw, _⟩
    · exact huniq' v w p n ho1 ho2
    · have hv' : v ∈ P'.erase (bin d a b) := Finset.mem_of_mem_erase hv
      rw [huniq' v (bin d a b) p n ho1 ho2] at hv'; exact absurd hv' (Finset.notMem_erase (bin d a b) P')
    · have hw' : w ∈ P'.erase (bin d a b) := Finset.mem_of_mem_erase hw
      rw [←huniq' (bin d a b) w p n ho1 ho2] at hw'; exact absurd hw' (Finset.notMem_erase (bin d a b) P')
    · rw [hv, hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, e1, hpb1⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, e2, hpb2⟩
    · exact Or.inl ⟨hv, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hv) hbQ
    · exact absurd (e1 ▸ hw) hbQ
    · refine Or.inr ⟨hrect' (bin d a b) p n p' n' ho1 ho2, e1, ?_⟩
      simp only [pickB] at hpb1 hpb2 ⊢
      by_cases hd0 : d = 0
      · rw [if_pos hd0] at hpb2 ⊢; exact hpb2
      · rw [if_neg hd0] at hpb1 ⊢; exact hpb1
  · intro v hv p n hpT hnT hpv hnv honly
    rcases Finset.mem_insert.mp hv with hvb | hvQ
    · subst v; have hnoU : ∀ u ∈ U, ¬(bit p u = true ∧ bit n u = false) := fun u hu =>
        honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)) (fun h => hbU (h ▸ hu))
      have hnoa : ¬(bit p a = true ∧ bit n a = false) := honly a (by simp) hab
      obtain ⟨w, hw, hpw, hnw⟩ := mono_row_difference tail rfl hpT hnT
      have hwz : w = bin d a b := (Finset.mem_insert.mp hw).resolve_right (fun hu => hnoU w hu ⟨hpw, hnw⟩)
      subst hwz
      have hoz : own' (bin d a b) p n := hcov' (bin d a b) hzP' p n hpT hnT hpw hnw
        (fun u hu huz => hnoU u ((Finset.mem_insert.mp hu).resolve_left huz))
      refine Or.inr ⟨hoz, rfl, ?_⟩
      rw [bit_bin] at hpw hnw
      simp only [pickB]
      rcases d01 with rfl | rfl <;>
        cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
        simp [pa, na, pb, nb'] at hpw hnw hnoa ⊢
    · refine Or.inl ⟨hvQ, ?_⟩
      have hvU : v ∈ U := hQU hvQ
      have hva : v ≠ a := (Finset.mem_erase.mp hvQ).1
      apply hcov' v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hvQ)) p n hpT hnT hpv hnv
      intro u hu huv
      rcases Finset.mem_insert.mp hu with rfl | huU
      · exact mono_bin_no_sep d01 (honly a (by simp) hva.symm) (honly b (by simp) (fun h => hbU (h ▸ hvU)))
      · exact honly u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU)) huv
theorem kwCover_live {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) :
    KWCover (k + 2 - S.card) S T := by
  classical
  induction run using Live.ind with
  | stop hp =>
    refine ⟨fun _ => ⟨0, by simp⟩, fun c => ?_⟩
    have hc0 : c.val = 0 := by have := c.isLt; simp at this; omega
    have hfilt : ({T} : Finset Sig).filter (fun _ => (⟨0, by simp⟩ : Fin (0 + 2 - ({T} : Finset Sig).card)) = c) = {T} := by
      ext v; simp [Fin.ext_iff, hc0]
    rw [hfilt]; exact kwIndep_singleton {T} T T
  | @binary k U a b d hd ha hb hab hfresh tail ih =>
    have hzU : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have d01 : d = 0 ∨ d = 1 := by rcases hd with h | ⟨h, _⟩; omega; exact Bool.noConfusion h
    have hcard' : (insert (bin d a b) U).card = U.card + 1 := Finset.card_insert_of_notMem hzU
    have hsz : (insert (bin d a b) U).card ≤ k + 1 := live_size tail
    obtain ⟨col', hcol'⟩ := ih
    have hm'_eq : k + 2 - (insert (bin d a b) U).card = k + 1 - U.card := by omega
    by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
    · have hS : insert a (insert b U) = U := by rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU]
      have hcardS : (insert a (insert b U)).card = U.card := by rw [hS]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = a then ⟨k + 2 - (insert (bin d a b) U).card, by omega⟩
        else if v = b then ⟨k + 2 - (insert (bin d a b) U).card + 1, by omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      by_cases hca : c.val = k + 2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {a} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hca]
          constructor
          · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv; omega
            · dsimp at hv; have := (col' v).isLt; omega
          · rintro rfl; simp
        rw [hfilt]; exact kwIndep_singleton _ T a
      · by_cases hcb : c.val = k + 2 - (insert (bin d a b) U).card + 1
        · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {b} := by
            ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hcb]
            constructor
            · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
              · dsimp at hv; omega
              · exact h2
              · dsimp at hv; have := (col' v).isLt; omega
            · rintro rfl; simp [hab.symm]
          rw [hfilt]; exact kwIndep_singleton _ T b
        · have hclt : c.val < k + 2 - (insert (bin d a b) U).card := by have := c.isLt; omega
          let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, hclt⟩
          let P := (insert a (insert b U)).filter (fun v => col v = c)
          have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
            intro v hv; simp only [P, Finset.mem_filter, col, Fin.ext_iff, c'] at hv ⊢
            obtain ⟨hvS, hvcol⟩ := hv
            have hva : v ≠ a := by rintro rfl; simp at hvcol; exact hca hvcol.symm
            have hvb : v ≠ b := by rintro rfl; simp [hab.symm] at hvcol; exact hcb hvcol.symm
            simp only [hva, hvb, ↓reduceIte] at hvcol
            exact ⟨Finset.mem_insert_of_mem (hS ▸ hvS), hvcol⟩
          have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, ↓reduceIte, Fin.ext_iff] at hm; exact hca hm.2.symm
          have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, hab.symm, ↓reduceIte, Fin.ext_iff] at hm; exact hcb hm.2.symm
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcardS : (insert a (insert b U)).card = U.card + 1 := by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU), Finset.card_insert_of_notMem hbU]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = a then ⟨k + 2 - (insert (bin d a b) U).card, by omega⟩
        else if v = b then ⟨(col' (bin d a b)).val, by have := (col' (bin d a b)).isLt; omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      by_cases hca : c.val = k + 2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {a} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hca]
          constructor
          · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv; have := (col' (bin d a b)).isLt; omega
            · dsimp at hv; have := (col' v).isLt; omega
          · rintro rfl; simp
        rw [hfilt]; exact kwIndep_singleton _ T a
      · have hclt : c.val < k + 2 - (insert (bin d a b) U).card := by have := c.isLt; omega
        let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, hclt⟩
        by_cases hcz : col' (bin d a b) = c'
        · have hczv : (col' (bin d a b)).val = c.val := Fin.ext_iff.mp hcz
          have hfilt : (insert a (insert b U)).filter (fun v => col v = c) =
              insert b ((((insert (bin d a b) U).filter (fun v => col' v = c')).erase (bin d a b)).erase a) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, col, Fin.ext_iff, c']
            constructor
            · rintro ⟨hvS, hvcol⟩
              by_cases hva : v = a
              · subst hva; simp at hvcol; exact absurd hvcol.symm hca
              · by_cases hvb : v = b
                · exact Or.inl hvb
                · simp only [hva, hvb, ↓reduceIte] at hvcol
                  have hvU : v ∈ U := by rcases hvS with rfl | rfl | h; exact absurd rfl hva; exact absurd rfl hvb; exact h
                  exact Or.inr ⟨hva, fun h => hzU (h ▸ hvU), Or.inr hvU, hvcol⟩
            · rintro (rfl | ⟨hva, hvz, hv', hvcol⟩)
              · exact ⟨Or.inr (Or.inl rfl), by simp [hab.symm, hczv]⟩
              · have hvU : v ∈ U := hv'.resolve_left hvz
                have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
                exact ⟨Or.inr (Or.inr hvU), by simp [hva, hvb, hvcol]⟩
          rw [hfilt]
          exact kwIndep_fork1 d01 hab hbU (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨by simp, hcz⟩) tail (hcol' c')
        · let P := (insert a (insert b U)).filter (fun v => col v = c)
          have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
            intro v hv; simp only [P, Finset.mem_filter, col, Fin.ext_iff, c'] at hv ⊢
            obtain ⟨hvS, hvcol⟩ := hv
            have hva : v ≠ a := by rintro rfl; simp at hvcol; exact hca hvcol.symm
            have hvb : v ≠ b := by rintro rfl; simp [hab.symm] at hvcol; exact hcz (Fin.ext hvcol)
            simp only [hva, hvb, ↓reduceIte] at hvcol
            have hvU : v ∈ U := by rcases Finset.mem_insert.mp hvS with rfl | h; exact absurd rfl hva; exact (Finset.mem_insert.mp h).resolve_left hvb
            exact ⟨Finset.mem_insert_of_mem hvU, hvcol⟩
          have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, ↓reduceIte, Fin.ext_iff] at hm; exact hca hm.2.symm
          have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, hab.symm, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcomm : bin d a b = bin d b a := by rcases d01 with rfl | rfl <;> simp [bin, BitVec.and_comm, BitVec.or_comm]
      have hcardS : (insert a (insert b U)).card = U.card + 1 := by
        rw [Finset.insert_eq_of_mem hbU, Finset.card_insert_of_notMem haU]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = b then ⟨k + 2 - (insert (bin d a b) U).card, by omega⟩
        else if v = a then ⟨(col' (bin d a b)).val, by have := (col' (bin d a b)).isLt; omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      by_cases hcb : c.val = k + 2 - (insert (bin d a b) U).card
      · have hfilt : (insert a (insert b U)).filter (fun v => col v = c) = {b} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_singleton, col, Fin.ext_iff, hcb]
          constructor
          · rintro ⟨_, hv⟩; split_ifs at hv with h1 h2
            · exact h1
            · dsimp at hv; have := (col' (bin d a b)).isLt; omega
            · dsimp at hv; have := (col' v).isLt; omega
          · rintro rfl; simp
        rw [hfilt]; exact kwIndep_singleton _ T b
      · have hclt : c.val < k + 2 - (insert (bin d a b) U).card := by have := c.isLt; omega
        let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, hclt⟩
        by_cases hcz : col' (bin d a b) = c'
        · have hczv : (col' (bin d a b)).val = c.val := Fin.ext_iff.mp hcz
          have hfilt : (insert a (insert b U)).filter (fun v => col v = c) =
              insert a ((((insert (bin d a b) U).filter (fun v => col' v = c')).erase (bin d a b)).erase b) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, col, Fin.ext_iff, c']
            constructor
            · rintro ⟨hvS, hvcol⟩
              by_cases hvb : v = b
              · subst hvb; simp at hvcol; exact absurd hvcol.symm hcb
              · by_cases hva : v = a
                · exact Or.inl hva
                · simp only [hvb, hva, ↓reduceIte] at hvcol
                  have hvU : v ∈ U := by rcases hvS with rfl | rfl | h; exact absurd rfl hva; exact absurd rfl hvb; exact h
                  exact Or.inr ⟨hvb, fun h => hzU (h ▸ hvU), Or.inr hvU, hvcol⟩
            · rintro (rfl | ⟨hvb, hvz, hv', hvcol⟩)
              · exact ⟨Or.inl rfl, by simp [hab, hczv]⟩
              · have hvU : v ∈ U := hv'.resolve_left hvz
                have hva : v ≠ a := fun h => haU (h ▸ hvU)
                exact ⟨Or.inr (Or.inr hvU), by simp [hvb, hva, hvcol]⟩
          rw [hfilt, Finset.insert_comm a b U]
          have hmem' : bin d b a ∈ (insert (bin d b a) U).filter (fun v => col' v = c') := by
            rw [←hcomm]; exact Finset.mem_filter.mpr ⟨by simp, hcz⟩
          have htail' : Live false T k (insert (bin d b a) U) := by rw [←hcomm]; exact tail
          have hcc' : KWIndep (insert (bin d b a) U) T ((insert (bin d b a) U).filter (fun v => col' v = c')) := by
            rw [←hcomm]; exact hcol' c'
          have h1 := kwIndep_fork1 d01 hab.symm haU (Finset.filter_subset _ _) hmem' htail' hcc'
          rw [←hcomm] at h1; exact h1
        · let P := (insert a (insert b U)).filter (fun v => col v = c)
          have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
            intro v hv; simp only [P, Finset.mem_filter, col, Fin.ext_iff, c'] at hv ⊢
            obtain ⟨hvS, hvcol⟩ := hv
            have hvb : v ≠ b := by rintro rfl; simp at hvcol; exact hcb hvcol.symm
            have hva : v ≠ a := by rintro rfl; simp [hab] at hvcol; exact hcz (Fin.ext hvcol)
            simp only [hvb, hva, ↓reduceIte] at hvcol
            have hvU : v ∈ U := by rcases Finset.mem_insert.mp hvS with rfl | h; exact absurd rfl hva; exact (Finset.mem_insert.mp h).resolve_left hvb
            exact ⟨Finset.mem_insert_of_mem hvU, hvcol⟩
          have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, ↓reduceIte, Fin.ext_iff] at hm; exact hcb hm.2.symm
          have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, hab, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
          exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
    · have hcardS : (insert a (insert b U)).card = U.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, haU]), Finset.card_insert_of_notMem hbU]
      let col : Sig → Fin ((k + 1) + 2 - (insert a (insert b U)).card) := fun v =>
        if v = a ∨ v = b then ⟨(col' (bin d a b)).val, by have := (col' (bin d a b)).isLt; omega⟩
        else ⟨(col' v).val, by have := (col' v).isLt; omega⟩
      refine ⟨col, fun c => ?_⟩
      let c' : Fin (k + 2 - (insert (bin d a b) U).card) := ⟨c.val, by have := c.isLt; omega⟩
      by_cases hcz : col' (bin d a b) = c'
      · have hczv : (col' (bin d a b)).val = c.val := Fin.ext_iff.mp hcz
        have hfilt : (insert a (insert b U)).filter (fun v => col v = c) =
            insert a (insert b (((insert (bin d a b) U).filter (fun v => col' v = c')).erase (bin d a b))) := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, col, Fin.ext_iff, c']
          constructor
          · rintro ⟨hvS, hvcol⟩
            by_cases hva : v = a
            · exact Or.inl hva
            · by_cases hvb : v = b
              · exact Or.inr (Or.inl hvb)
              · simp only [hva, hvb, or_self, ↓reduceIte] at hvcol
                have hvU : v ∈ U := by rcases hvS with rfl | rfl | h; exact absurd rfl hva; exact absurd rfl hvb; exact h
                exact Or.inr (Or.inr ⟨fun h => hzU (h ▸ hvU), Or.inr hvU, hvcol⟩)
          · rintro (rfl | rfl | ⟨hvz, hv', hvcol⟩)
            · exact ⟨Or.inl rfl, by simp [hczv]⟩
            · exact ⟨Or.inr (Or.inl rfl), by simp [hczv]⟩
            · have hvU : v ∈ U := hv'.resolve_left hvz
              have hva : v ≠ a := fun h => haU (h ▸ hvU)
              have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
              exact ⟨Or.inr (Or.inr hvU), by simp [hva, hvb, hvcol]⟩
        rw [hfilt]
        exact kwIndep_fork2 d01 hab haU hbU (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨by simp, hcz⟩) tail (hcol' c')
      · let P := (insert a (insert b U)).filter (fun v => col v = c)
        have haP : a ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, true_or, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
        have hbP : b ∉ P := by intro hm; simp only [P, Finset.mem_filter, col, or_true, ↓reduceIte, Fin.ext_iff] at hm; exact hcz (Fin.ext hm.2)
        have hPU : P ⊆ U := by
          intro v hv; have hvS := (Finset.mem_filter.mp hv).1
          exact ((Finset.mem_insert.mp hvS).resolve_left (fun h => haP (h ▸ hv)) |> Finset.mem_insert.mp).resolve_left (fun h => hbP (h ▸ hv))
        have hPsub : P ⊆ (insert (bin d a b) U).filter (fun v => col' v = c') := by
          intro v hv
          have hvU := hPU hv
          have hva : v ≠ a := fun h => haU (h ▸ hvU)
          have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
          have hvcol := (Finset.mem_filter.mp hv).2
          simp only [col, hva, hvb, or_self, ↓reduceIte, Fin.ext_iff] at hvcol
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hvU, Fin.ext hvcol⟩
        exact kwIndep_drop d01 haP hbP (kwIndep_subset hPsub (hcol' c'))
def kwEdgeF (l : List Nat) (q : KwD) : Option (Nat × Nat) :=
  let a := findW l q.1 q.2.2.1
  let b := findW l q.1 q.2.2.2.2.1
  bif only l q.1 q.2.2.1 a && only l q.2.2.2.1 q.2.1 a &&
      only l q.1 q.2.2.2.2.1 b && only l q.2.2.2.2.2 q.2.1 b && !(Nat.beq a b) then
    some (a, b)
  else none
private lemma only_in_live {l : List Nat} {T k p n a : Nat}
    (run : Live false (W T) k (l.map W).toFinset)
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), W a ∈ (l.map W).toFinset ∧
      bit ⟨p, hp⟩ (W a) = true ∧ bit ⟨n, hn⟩ (W a) = false ∧
      ∀ u ∈ (l.map W).toFinset, u ≠ W a → ¬(bit ⟨p, hp⟩ u = true ∧ bit ⟨n, hn⟩ u = false) := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  obtain ⟨v, hv, hpv, hnv⟩ := mono_row_difference run rfl (r := ⟨p, hp⟩) (s := ⟨n, hn⟩)
    (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  rw [bit_W] at hpv hnv
  have hxa : x = a := by
    rcases hl x hx with (h | h) | h
    · rw [h] at hpv; exact Bool.noConfusion hpv
    · rw [h] at hnv; exact Bool.noConfusion hnv
    · exact Nat.eq_of_beq_eq_true h
  subst hxa
  refine ⟨hp, hn, hv, by rw [bit_W]; exact hpv, by rw [bit_W]; exact hnv, ?_⟩
  intro u hu hne ⟨hpu, hnu⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  rw [bit_W] at hpu hnu
  rcases hl y hy with (h | h) | h
  · rw [h] at hpu; exact Bool.noConfusion hpu
  · rw [h] at hnu; exact Bool.noConfusion hnu
  · exact hne (by rw [Nat.eq_of_beq_eq_true h])
private lemma kwEdgeF_diff {T k m : Nat} {l : List Nat} (lt : ∀ x ∈ l, x < 2^64)
    (run : Live false (W T) k (l.map W).toFinset)
    {col : Sig → Fin m} (hcol : ∀ c : Fin m, KWIndep (l.map W).toFinset (W T) ((l.map W).toFinset.filter fun v => col v = c))
    {q : KwD} (hT : kwOK T q = true) {a b : Nat} (he : kwEdgeF l q = some (a, b)) :
    col (W a) ≠ col (W b) := by
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  dsimp only [kwEdgeF] at he
  cases hchk : (only l q.1 q.2.2.1 (findW l q.1 q.2.2.1) && only l q.2.2.2.1 q.2.1 (findW l q.1 q.2.2.1) &&
      only l q.1 q.2.2.2.2.1 (findW l q.1 q.2.2.2.2.1) && only l q.2.2.2.2.2 q.2.1 (findW l q.1 q.2.2.2.2.1) &&
      !(Nat.beq (findW l q.1 q.2.2.1) (findW l q.1 q.2.2.2.2.1)))
  · rw [hchk, Bool.cond_false] at he; cases he
  · rw [hchk, Bool.cond_true] at he
    have ha_eq : a = findW l q.1 q.2.2.1 := (Prod.mk.inj (Option.some.inj he)).1.symm
    have hb_eq : b = findW l q.1 q.2.2.2.2.1 := (Prod.mk.inj (Option.some.inj he)).2.symm
    subst ha_eq; subst hb_eq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hne⟩ := hchk
    obtain ⟨hp, hna, haM, hpa1, hna1, ho1⟩ := only_in_live run h1 t1 t5
    obtain ⟨hpa, hn, _, hpa2, hna2, ho2⟩ := only_in_live run h2 t2 t4
    obtain ⟨_, hnb, hbM, hpb1, hnb1, ho3⟩ := only_in_live run h3 t1 t6
    obtain ⟨hpb, _, _, hpb2, hnb2, ho4⟩ := only_in_live run h4 t3 t4
    intro hceq
    let c := col (W (findW l q.1 q.2.2.1))
    obtain ⟨own, _, huniq, hrect, hcov⟩ := hcol c
    have haP : W (findW l q.1 q.2.2.1) ∈ (l.map W).toFinset.filter (fun v => col v = c) := Finset.mem_filter.mpr ⟨haM, rfl⟩
    have hbP : W (findW l q.1 q.2.2.2.2.1) ∈ (l.map W).toFinset.filter (fun v => col v = c) := Finset.mem_filter.mpr ⟨hbM, hceq.symm⟩
    have oa1 := hcov _ haP ⟨q.1, hp⟩ ⟨q.2.2.1, hna⟩ (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t5) hpa1 hna1 ho1
    have oa2 := hcov _ haP ⟨q.2.2.2.1, hpa⟩ ⟨q.2.1, hn⟩ (by rw [bit_W]; exact t2) (by rw [bit_W]; exact t4) hpa2 hna2 ho2
    have oa := hrect _ _ _ _ _ oa1 oa2
    have ob1 := hcov _ hbP ⟨q.1, hp⟩ ⟨q.2.2.2.2.1, hnb⟩ (by rw [bit_W]; exact t1) (by rw [bit_W]; exact t6) hpb1 hnb1 ho3
    have ob2 := hcov _ hbP ⟨q.2.2.2.2.2, hpb⟩ ⟨q.2.1, hn⟩ (by rw [bit_W]; exact t3) (by rw [bit_W]; exact t4) hpb2 hnb2 ho4
    have ob := hrect _ _ _ _ _ ob1 ob2
    have hW := huniq _ _ _ _ oa ob
    have fw : ∀ p n, findW l p n < 2^64 := by
      intro p n; unfold findW
      cases hf : l.find? (fun x => Nat.testBit x p && !(Nat.testBit x n)) with
      | none => exact Nat.two_pow_pos 64
      | some x => exact lt x (List.mem_of_find?_eq_some hf)
    have heq := W_inj (fw _ _) (fw _ _) hW
    rw [heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
def kwK3 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 : Nat) : Bool :=
  match kwEdgeF l (kwAt e0), kwEdgeF l (kwAt e1), kwEdgeF l (kwAt e2) with
  | some (a, b), some (b', c), some (c', a') =>
    Nat.beq b b' && Nat.beq c c' && Nat.beq a a'
  | _, _, _ => false
theorem kwK3_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length = k) (lt : ∀ x ∈ l, x < 2^64)
    {e0 e1 e2 : Nat} (h0 : kwOK T (kwAt e0) = true) (h1 : kwOK T (kwAt e1) = true) (h2 : kwOK T (kwAt e2) = true)
    (h : kwK3 kwAt l e0 e1 e2 = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have hcard : (l.map W).toFinset.card = k := by rw [List.toFinset_card_of_nodup nd, List.length_map, size]
  have hle : k' + 2 - (l.map W).toFinset.card ≤ 2 := by omega
  obtain ⟨col, hcol⟩ := kwCover_live run
  unfold kwK3 at h
  cases r0 : kwEdgeF l (kwAt e0) with
  | none => rw [r0] at h; cases h
  | some p0 =>
    cases r1 : kwEdgeF l (kwAt e1) with
    | none => rw [r0, r1] at h; cases h
    | some p1 =>
      cases r2 : kwEdgeF l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h
        simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeF_diff lt run hcol h0 r0
        have d1 := kwEdgeF_diff lt run hcol h1 r1
        have d2 := kwEdgeF_diff lt run hcol h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2, ←Nat.eq_of_beq_eq_true h.2] at d2
        have c0 := (col (W p0.1)).isLt; have c1 := (col (W p0.2)).isLt; have c2 := (col (W p1.2)).isLt
        have n0 : (col (W p0.1)).val ≠ (col (W p0.2)).val := fun e => d0 (Fin.ext e)
        have n1 : (col (W p0.2)).val ≠ (col (W p1.2)).val := fun e => d1 (Fin.ext e)
        have n2 : (col (W p1.2)).val ≠ (col (W p0.1)).val := fun e => d2 (Fin.ext e)
        omega
def kwK4 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 e3 e4 e5 : Nat) : Bool :=
  match kwEdgeF l (kwAt e0), kwEdgeF l (kwAt e1), kwEdgeF l (kwAt e2),
        kwEdgeF l (kwAt e3), kwEdgeF l (kwAt e4), kwEdgeF l (kwAt e5) with
  | some (a, b), some (a1, c), some (a2, d), some (b1, c1), some (b2, d1), some (c2, d2) =>
    Nat.beq a a1 && Nat.beq a a2 && Nat.beq b b1 && Nat.beq b b2 && Nat.beq c c1 && Nat.beq c c2 && Nat.beq d d1 && Nat.beq d d2
  | _, _, _, _, _, _ => false
theorem kwK4_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length + 1 = k) (lt : ∀ x ∈ l, x < 2^64)
    {e0 e1 e2 e3 e4 e5 : Nat}
    (h0 : kwOK T (kwAt e0) = true) (h1 : kwOK T (kwAt e1) = true) (h2 : kwOK T (kwAt e2) = true)
    (h3 : kwOK T (kwAt e3) = true) (h4 : kwOK T (kwAt e4) = true) (h5 : kwOK T (kwAt e5) = true)
    (h : kwK4 kwAt l e0 e1 e2 e3 e4 e5 = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have hcard : (l.map W).toFinset.card + 1 = k := by rw [List.toFinset_card_of_nodup nd, List.length_map, size]
  have hle : k' + 2 - (l.map W).toFinset.card ≤ 3 := by omega
  obtain ⟨col, hcol⟩ := kwCover_live run
  unfold kwK4 at h
  cases r0 : kwEdgeF l (kwAt e0) with
  | none => rw [r0] at h; cases h
  | some p0 =>
  cases r1 : kwEdgeF l (kwAt e1) with
  | none => rw [r0, r1] at h; cases h
  | some p1 =>
  cases r2 : kwEdgeF l (kwAt e2) with
  | none => rw [r0, r1, r2] at h; cases h
  | some p2 =>
  cases r3 : kwEdgeF l (kwAt e3) with
  | none => rw [r0, r1, r2, r3] at h; cases h
  | some p3 =>
  cases r4 : kwEdgeF l (kwAt e4) with
  | none => rw [r0, r1, r2, r3, r4] at h; cases h
  | some p4 =>
  cases r5 : kwEdgeF l (kwAt e5) with
  | none => rw [r0, r1, r2, r3, r4, r5] at h; cases h
  | some p5 =>
    rw [r0, r1, r2, r3, r4, r5] at h
    simp only [Bool.and_eq_true] at h
    have d0 := kwEdgeF_diff lt run hcol h0 r0
    have d1 := kwEdgeF_diff lt run hcol h1 r1
    have d2 := kwEdgeF_diff lt run hcol h2 r2
    have d3 := kwEdgeF_diff lt run hcol h3 r3
    have d4 := kwEdgeF_diff lt run hcol h4 r4
    have d5 := kwEdgeF_diff lt run hcol h5 r5
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1] at d1
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.2] at d2
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.1.2, ←Nat.eq_of_beq_eq_true h.1.1.1.2] at d3
    rw [←Nat.eq_of_beq_eq_true h.1.1.1.1.2, ←Nat.eq_of_beq_eq_true h.1.2] at d4
    rw [←Nat.eq_of_beq_eq_true h.1.1.2, ←Nat.eq_of_beq_eq_true h.2] at d5
    have ca := (col (W p0.1)).isLt; have cb := (col (W p0.2)).isLt
    have cc := (col (W p1.2)).isLt; have cd := (col (W p2.2)).isLt
    have nab : (col (W p0.1)).val ≠ (col (W p0.2)).val := fun e => d0 (Fin.ext e)
    have nac : (col (W p0.1)).val ≠ (col (W p1.2)).val := fun e => d1 (Fin.ext e)
    have nad : (col (W p0.1)).val ≠ (col (W p2.2)).val := fun e => d2 (Fin.ext e)
    have nbc : (col (W p0.2)).val ≠ (col (W p1.2)).val := fun e => d3 (Fin.ext e)
    have nbd : (col (W p0.2)).val ≠ (col (W p2.2)).val := fun e => d4 (Fin.ext e)
    have ncd : (col (W p1.2)).val ≠ (col (W p2.2)).val := fun e => d5 (Fin.ext e)
    omega
def KWOwnU (S : Finset Sig) (T : Sig) (pol : Sig → Bool) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = pol v ∧ bit n v = !(pol v)) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
def KWRoomsU (S : Finset Sig) (T : Sig) : Prop :=
  ∃ pol owns, KWOwnU S T pol owns
def uPolA (d : Nat) (pz : Bool) : Bool := if d = 3 then !pz else pz
def uPolB (d : Nat) (pz : Bool) : Bool := if d = 2 then !pz else pz
def uPickA (d : Nat) (pz : Bool) (a : Sig) (p n : Row) : Prop :=
  if d = 0 then (if pz then bit n a = false else bit p a = false)
  else if d = 1 then (if pz then bit p a = true else bit n a = true)
  else if d = 2 then (if pz then bit n a = false else bit p a = false)
  else (if pz then bit n a = true else bit p a = true)
private lemma uPickA_valid {d : Nat} (hd : d < 4) (pz : Bool) (a b : Sig) (p n : Row)
    (hpz : bit p (bin d a b) = pz) (hnz : bit n (bin d a b) = !pz) :
    (uPickA d pz a p n → bit p a = uPolA d pz ∧ bit n a = !(uPolA d pz)) ∧
    (¬uPickA d pz a p n → bit p b = uPolB d pz ∧ bit n b = !(uPolB d pz)) := by
  rw [bit_bin] at hpz hnz
  have h4 : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h4 with rfl | rfl | rfl | rfl <;>
    cases pz <;> cases pa : bit p a <;> cases na : bit n a <;> cases pb : bit p b <;> cases nb' : bit n b <;>
    simp [uPickA, uPolA, uPolB, pa, na, pb, nb'] at hpz hnz ⊢
private lemma uPickA_rect {d : Nat} (pz : Bool) (a : Sig) (p n p' n' : Row) :
    (uPickA d pz a p n → uPickA d pz a p' n' → uPickA d pz a p n') ∧
    (¬uPickA d pz a p n → ¬uPickA d pz a p' n' → ¬uPickA d pz a p n') := by
  unfold uPickA
  split_ifs <;> exact ⟨fun h1 h2 => by assumption, fun h1 h2 => by assumption⟩
theorem kwLeafU (T : Sig) : KWRoomsU {T} T := by
  refine ⟨fun _ => true, fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨by simp, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn'⟩; exact ⟨rfl, hp, hn'⟩
theorem kwForkU {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 4)
    (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U) (hz : bin d a b ∉ U)
    (H : KWRoomsU (insert (bin d a b) U) T) : KWRoomsU (insert a (insert b U)) T := by
  classical
  obtain ⟨pol', own', htot', hval', huniq', hrect'⟩ := H
  let z := bin d a b
  let pz := pol' z
  let pol : Sig → Bool := fun v => if v = a then uPolA d pz else if v = b then uPolB d pz else pol' v
  let own : Sig → Row → Row → Prop := fun v p n =>
    (v ∈ U ∧ own' v p n) ∨
    (own' z p n ∧ ((v = a ∧ uPickA d pz a p n) ∨ (v = b ∧ ¬uPickA d pz a p n)))
  refine ⟨pol, own, ?_, ?_, ?_, ?_⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := htot' p n hp hn
    rcases Finset.mem_insert.mp (hval' v p n hv).1 with rfl | hvU
    · by_cases hpa : uPickA d pz a p n
      · exact ⟨a, Or.inr ⟨hv, Or.inl ⟨rfl, hpa⟩⟩⟩
      · exact ⟨b, Or.inr ⟨hv, Or.inr ⟨rfl, hpa⟩⟩⟩
    · exact ⟨v, Or.inl ⟨hvU, hv⟩⟩
  · intro v p n ho
    rcases ho with ⟨hvU, ho⟩ | ⟨ho, ⟨hveq, hpa⟩ | ⟨hveq, hpa⟩⟩
    · have hva : v ≠ a := fun h => ha (h ▸ hvU)
      have hvb : v ≠ b := fun h => hb (h ▸ hvU)
      obtain ⟨_, hpv, hnv⟩ := hval' v p n ho
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU), by simp [pol, hva, hvb, hpv, hnv]⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).1 hpa
      exact ⟨by simp, by simp [pol, hv.1, hv.2]⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).2 hpa
      exact ⟨by simp, by simp [pol, hab.symm, hv.1, hv.2]⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨hvU, ho1⟩ | ⟨ho1, ⟨hv, hpa1⟩ | ⟨hv, hpa1⟩⟩ <;>
      rcases h2 with ⟨hwU, ho2⟩ | ⟨ho2, ⟨hw, hpa2⟩ | ⟨hw, hpa2⟩⟩
    · exact huniq' v w p n ho1 ho2
    · have e := huniq' v z p n ho1 ho2; rw [e] at hvU; exact absurd hvU hz
    · have e := huniq' v z p n ho1 ho2; rw [e] at hvU; exact absurd hvU hz
    · have e := huniq' z w p n ho1 ho2; rw [←e] at hwU; exact absurd hwU hz
    · rw [hv, hw]
    · exact absurd hpa1 hpa2
    · have e := huniq' z w p n ho1 ho2; rw [←e] at hwU; exact absurd hwU hz
    · exact absurd hpa2 hpa1
    · rw [hv, hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hvU, ho1⟩ | ⟨ho1, ⟨e1, hpa1⟩ | ⟨e1, hpa1⟩⟩ <;>
      rcases h2 with ⟨hwU, ho2⟩ | ⟨ho2, ⟨e2, hpa2⟩ | ⟨e2, hpa2⟩⟩
    · exact Or.inl ⟨hvU, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ hvU) ha
    · exact absurd (e2 ▸ hvU) hb
    · exact absurd (e1 ▸ hwU) ha
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2, Or.inl ⟨e1, (uPickA_rect pz a p n p' n').1 hpa1 hpa2⟩⟩
    · exact absurd (e1.symm.trans e2) hab
    · exact absurd (e1 ▸ hwU) hb
    · exact absurd (e1.symm.trans e2) hab.symm
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2, Or.inr ⟨e1, (uPickA_rect pz a p n p' n').2 hpa1 hpa2⟩⟩
theorem kwTightU {T : Sig} {k : Nat} {S : Finset Sig} (run : Live true T k S) (tight : S.card = k + 1) :
    KWRoomsU S T := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    exact kwLeafU T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    have hd4 : d < 4 := by rcases hd with h | ⟨_, h⟩ <;> omega
    exact kwForkU hd4 hab ha hb fresh (ih tail eq)
def KWSplitU (S : Finset Sig) (T : Sig) : Prop :=
  ∃ (A : Finset Sig) (g : Sig), A ⊆ S ∧ KWRoomsU A g ∧
    ∃ (pol0 : Sig → Bool) (own0 : Sig → Row → Row → Prop),
      (∀ v p n, own0 v p n → v ∈ S \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v)) ∧
      (∀ v w p n, own0 v p n → own0 w p n → v = w) ∧
      (∀ v p n p' n', own0 v p n → own0 v p' n' → own0 v p n') ∧
      (∀ p n, bit p T = true → bit n T = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
private lemma kwSplitU_keep {T a b : Sig} {U : Finset Sig} {d : Nat} (hd : d < 4)
    (hab : a ≠ b) (haU : a ∈ U) (hbU : b ∉ U) (hzU : bin d a b ∉ U)
    (H : KWRoomsU (insert (bin d a b) U) T) : KWSplitU (insert a (insert b U)) T := by
  classical
  obtain ⟨pol', own', htot', hval', huniq', hrect'⟩ := H
  let z := bin d a b
  let pz := pol' z
  have hS : insert a (insert b U) = insert b U := Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU)
  refine ⟨{a}, a, by simp, kwLeafU a, fun v => if v = b then uPolB d pz else pol' v,
    fun v p n => (v ∈ U.erase a ∧ own' v p n) ∨ (own' z p n ∧ v = b ∧ ¬uPickA d pz a p n), ?_, ?_, ?_, ?_⟩
  · intro v p n ho
    rcases ho with ⟨hv, ho⟩ | ⟨ho, hveq, hnb⟩
    · obtain ⟨hva, hvU⟩ := Finset.mem_erase.mp hv
      have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
      obtain ⟨_, hpv, hnv⟩ := hval' v p n ho
      exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU), by simp [hva]⟩, by simp [hvb, hpv, hnv]⟩
    · subst v
      obtain ⟨_, hpz, hnz⟩ := hval' z p n ho
      have hv := (uPickA_valid hd pz a b p n hpz hnz).2 hnb
      exact ⟨Finset.mem_sdiff.mpr ⟨by simp, by simp [hab.symm]⟩, by simp [hv.1, hv.2]⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, hv, _⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, hw, _⟩
    · exact huniq' v w p n ho1 ho2
    · have hvU : v ∈ U := Finset.mem_of_mem_erase hv; rw [huniq' v z p n ho1 ho2] at hvU; exact absurd hvU hzU
    · have hwU : w ∈ U := Finset.mem_of_mem_erase hw; rw [←huniq' z w p n ho1 ho2] at hwU; exact absurd hwU hzU
    · rw [hv, hw]
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, rfl, hnb1⟩ <;> rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, e2, hnb2⟩
    · exact Or.inl ⟨hv, hrect' v p n p' n' ho1 ho2⟩
    · exact absurd (e2 ▸ Finset.mem_of_mem_erase hv) hbU
    · exact absurd (Finset.mem_of_mem_erase hw) hbU
    · exact Or.inr ⟨hrect' z p n p' n' ho1 ho2, rfl, (uPickA_rect pz a p n p' n').2 hnb1 hnb2⟩
  · intro p n hpT hnT
    obtain ⟨v, hv⟩ := htot' p n hpT hnT
    rcases Finset.mem_insert.mp (hval' v p n hv).1 with rfl | hvU
    · by_cases hpa : uPickA d pz a p n
      · right; obtain ⟨_, hpz, hnz⟩ := hval' z p n hv
        have ha1 := (uPickA_valid hd pz a b p n hpz hnz).1 hpa
        rw [ha1.1, ha1.2]; cases uPolA d pz <;> simp
      · left; exact ⟨b, Or.inr ⟨hv, rfl, hpa⟩⟩
    · by_cases hva : v = a
      · subst hva; right; obtain ⟨_, hpv, hnv⟩ := hval' v p n hv
        rw [hpv, hnv]; cases pol' v <;> simp
      · left; exact ⟨v, Or.inl ⟨Finset.mem_erase.mpr ⟨hva, hvU⟩, hv⟩⟩
theorem kwSplitU_live {T : Sig} {k : Nat} {S : Finset Sig} (run : Live true T k S) (hcard : S.card = k) :
    KWSplitU S T := by
  classical
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, _⟩ := run
    simp at hcard
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have hzU : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have hd4 : d < 4 := by rcases hd with h | ⟨_, h⟩ <;> omega
    have hcard' : (insert (bin d a b) U).card = U.card + 1 := Finset.card_insert_of_notMem hzU
    have li := live_size tail
    by_cases haU : a ∈ U
    · by_cases hbU : b ∈ U
      · rw [Finset.insert_eq_of_mem hbU, Finset.insert_eq_of_mem haU] at hcard; omega
      · rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem haU), Finset.card_insert_of_notMem hbU] at hcard
        exact kwSplitU_keep hd4 hab haU hbU hzU (kwTightU tail (by omega))
    · by_cases hbU : b ∈ U
      · rw [Finset.insert_eq_of_mem hbU, Finset.card_insert_of_notMem haU] at hcard
        have hfl := flip_flip hd
        have hfl4 : flipOp d < 4 := by rcases hfl.1 with h | ⟨_, h⟩ <;> omega
        have hbf : bin d a b = bin (flipOp d) b a := bin_flip hd a b
        have hzU' : bin (flipOp d) b a ∉ U := by rw [←hbf]; exact hzU
        have htail' : Live true T k (insert (bin (flipOp d) b a) U) := by rw [←hbf]; exact tail
        have hcard'' : (insert (bin (flipOp d) b a) U).card = k + 1 := by rw [←hbf]; omega
        rw [Finset.insert_comm a b U]
        exact kwSplitU_keep hfl4 hab.symm hbU haU hzU' (kwTightU htail' hcard'')
      · rw [Finset.card_insert_of_notMem (by simp [hab, haU]), Finset.card_insert_of_notMem hbU] at hcard
        obtain ⟨A, g, hAS', hAg, pol0, own0, hval0, huniq0, hrect0, hcov0⟩ := ih tail (by omega)
        set z := bin d a b
        by_cases hzA : z ∈ A
        · let A' := insert a (insert b (A.erase z))
          have hAEU : A.erase z ⊆ U := by
            intro v hv; obtain ⟨hvz, hvA⟩ := Finset.mem_erase.mp hv
            exact (Finset.mem_insert.mp (hAS' hvA)).resolve_left hvz
          have hAeq : insert z (A.erase z) = A := Finset.insert_erase hzA
          have hAg0 : KWRoomsU (insert (bin d a b) (A.erase z)) g := by change KWRoomsU (insert z (A.erase z)) g; rw [hAeq]; exact hAg
          have hAg' : KWRoomsU A' g := kwForkU hd4 hab (fun h => haU (hAEU h)) (fun h => hbU (hAEU h))
            (Finset.notMem_erase z A) hAg0
          have hsdiff : insert a (insert b U) \ A' = insert z U \ A := by
            ext v; simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
            constructor
            · rintro ⟨rfl | rfl | hvU, hva, hvb, hvA⟩
              · exact absurd rfl hva
              · exact absurd rfl hvb
              · exact ⟨Or.inr hvU, fun h => hvA ⟨fun e => hzU (e ▸ hvU), h⟩⟩
            · rintro ⟨rfl | hvU, hvA⟩
              · exact absurd hzA hvA
              · exact ⟨Or.inr (Or.inr hvU), fun e => haU (e ▸ hvU), fun e => hbU (e ▸ hvU), fun h => hvA h.2⟩
          refine ⟨A', g, ?_, hAg', pol0, own0, ?_, huniq0, hrect0, hcov0⟩
          · intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv1; simp
            rcases Finset.mem_insert.mp hv1 with rfl | hv2; simp
            exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hAEU hv2))
          · intro v p n ho; rw [hsdiff]; exact hval0 v p n ho
        · have hAU : A ⊆ U := fun v hv => (Finset.mem_insert.mp (hAS' hv)).resolve_left (fun e => hzA (e ▸ hv))
          have haA : a ∉ A := fun h => haU (hAU h)
          have hbA : b ∉ A := fun h => hbU (hAU h)
          let pz := pol0 z
          let pol : Sig → Bool := fun v => if v = a then uPolA d pz else if v = b then uPolB d pz else pol0 v
          let own : Sig → Row → Row → Prop := fun v p n =>
            (v ∈ U \ A ∧ own0 v p n) ∨
            (own0 z p n ∧ ((v = a ∧ uPickA d pz a p n) ∨ (v = b ∧ ¬uPickA d pz a p n)))
          refine ⟨A, g, fun v hv => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hAU hv)), hAg,
            pol, own, ?_, ?_, ?_, ?_⟩
          · intro v p n ho
            rcases ho with ⟨hvUA, ho⟩ | ⟨ho, ⟨hveq, hpa⟩ | ⟨hveq, hpa⟩⟩
            · obtain ⟨hvU, hvA⟩ := Finset.mem_sdiff.mp hvUA
              have hva : v ≠ a := fun h => haU (h ▸ hvU)
              have hvb : v ≠ b := fun h => hbU (h ▸ hvU)
              obtain ⟨_, hpv, hnv⟩ := hval0 v p n ho
              exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hvU), hvA⟩, by simp [pol, hva, hvb, hpv, hnv]⟩
            · subst v
              obtain ⟨_, hpz, hnz⟩ := hval0 z p n ho
              have hv := (uPickA_valid hd4 pz a b p n hpz hnz).1 hpa
              exact ⟨Finset.mem_sdiff.mpr ⟨by simp, haA⟩, by simp [pol, hv.1, hv.2]⟩
            · subst v
              obtain ⟨_, hpz, hnz⟩ := hval0 z p n ho
              have hv := (uPickA_valid hd4 pz a b p n hpz hnz).2 hpa
              exact ⟨Finset.mem_sdiff.mpr ⟨by simp, hbA⟩, by simp [pol, hab.symm, hv.1, hv.2]⟩
          · intro v w p n h1 h2
            rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, ⟨hv, hpa1⟩ | ⟨hv, hpa1⟩⟩ <;>
              rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, ⟨hw, hpa2⟩ | ⟨hw, hpa2⟩⟩
            · exact huniq0 v w p n ho1 ho2
            · have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1; rw [huniq0 v z p n ho1 ho2] at hvU; exact absurd hvU hzU
            · have hvU : v ∈ U := (Finset.mem_sdiff.mp hv).1; rw [huniq0 v z p n ho1 ho2] at hvU; exact absurd hvU hzU
            · have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1; rw [←huniq0 z w p n ho1 ho2] at hwU; exact absurd hwU hzU
            · rw [hv, hw]
            · exact absurd hpa1 hpa2
            · have hwU : w ∈ U := (Finset.mem_sdiff.mp hw).1; rw [←huniq0 z w p n ho1 ho2] at hwU; exact absurd hwU hzU
            · exact absurd hpa2 hpa1
            · rw [hv, hw]
          · intro v p n p' n' h1 h2
            rcases h1 with ⟨hv, ho1⟩ | ⟨ho1, ⟨e1, hpa1⟩ | ⟨e1, hpa1⟩⟩ <;>
              rcases h2 with ⟨hw, ho2⟩ | ⟨ho2, ⟨e2, hpa2⟩ | ⟨e2, hpa2⟩⟩
            · exact Or.inl ⟨hv, hrect0 v p n p' n' ho1 ho2⟩
            · exact absurd (e2 ▸ (Finset.mem_sdiff.mp hv).1) haU
            · exact absurd (e2 ▸ (Finset.mem_sdiff.mp hv).1) hbU
            · exact absurd (e1 ▸ (Finset.mem_sdiff.mp hw).1) haU
            · exact Or.inr ⟨hrect0 z p n p' n' ho1 ho2, Or.inl ⟨e1, (uPickA_rect pz a p n p' n').1 hpa1 hpa2⟩⟩
            · exact absurd (e1.symm.trans e2) hab
            · exact absurd (e1 ▸ (Finset.mem_sdiff.mp hw).1) hbU
            · exact absurd (e1.symm.trans e2) hab.symm
            · exact Or.inr ⟨hrect0 z p n p' n' ho1 ho2, Or.inr ⟨e1, (uPickA_rect pz a p n p' n').2 hpa1 hpa2⟩⟩
          · intro p n hpT hnT
            rcases hcov0 p n hpT hnT with ⟨v, hv⟩ | hg
            · obtain ⟨hvSA, _, _⟩ := hval0 v p n hv
              obtain ⟨hvS', hvA⟩ := Finset.mem_sdiff.mp hvSA
              rcases Finset.mem_insert.mp hvS' with rfl | hvU
              · by_cases hpa : uPickA d pz a p n
                · exact Or.inl ⟨a, Or.inr ⟨hv, Or.inl ⟨rfl, hpa⟩⟩⟩
                · exact Or.inl ⟨b, Or.inr ⟨hv, Or.inr ⟨rfl, hpa⟩⟩⟩
              · exact Or.inl ⟨v, Or.inl ⟨Finset.mem_sdiff.mpr ⟨hvU, hvA⟩, hv⟩⟩
            · exact Or.inr hg
def onlyU (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => (Nat.testBit x p == Nat.testBit x n) || Nat.beq x a)
def findWU (l : List Nat) (p n : Nat) : Nat :=
  (l.find? (fun x => Nat.testBit x p != Nat.testBit x n)).getD 0
def kwPolU (l : List Nat) (q : KwD) : Option Nat :=
  let a := findWU l q.1 q.2.2.1
  bif onlyU l q.1 q.2.2.1 a && onlyU l q.2.2.2.1 q.2.1 a && (Nat.testBit a q.1 != Nat.testBit a q.2.2.2.1) then
    some a
  else none
def kwEdgeU (l : List Nat) (q : KwD) : Option (Nat × Nat) :=
  let a := findWU l q.1 q.2.2.1
  let b := findWU l q.1 q.2.2.2.2.1
  bif onlyU l q.1 q.2.2.1 a && onlyU l q.2.2.2.1 q.2.1 a && (Nat.testBit a q.1 == Nat.testBit a q.2.2.2.1) &&
      onlyU l q.1 q.2.2.2.2.1 b && onlyU l q.2.2.2.2.2 q.2.1 b && (Nat.testBit b q.1 == Nat.testBit b q.2.2.2.2.2) &&
      !(Nat.beq a b) then
    some (a, b)
  else none
def kwListU (l : List Nat) (q : KwD) : Bool :=
  bif Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1 then (kwPolU l q).isSome
  else (kwEdgeU l q).isSome
private lemma onlyU_own {l : List Nat} {T p n a : Nat} {pol : Sig → Bool} {own : Sig → Row → Row → Prop}
    (H : KWOwnU (l.map W).toFinset (W T) pol own)
    (h : onlyU l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), own (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [onlyU, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.1 ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.2.1 v _ _ hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with heq | hxa
  · rw [h1, h2] at heq; cases pol (W x) <;> simp at heq
  · rw [Nat.eq_of_beq_eq_true hxa] at hv; exact hv
private lemma findWU_lt {l : List Nat} (lt : ∀ x ∈ l, x < 2^64) (p n : Nat) : findWU l p n < 2^64 := by
  unfold findWU
  cases hf : l.find? (fun x => Nat.testBit x p != Nat.testBit x n) with
  | none => exact Nat.two_pow_pos 64
  | some x => exact lt x (List.mem_of_find?_eq_some hf)
theorem kwU0_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1)
    (lt : ∀ x ∈ l, x < 2^64) (q : KwD) (hT : kwOK T q = true) (h : kwListU l q = true) :
    Impossible true (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨pol, own, H⟩ := kwTightU run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  dsimp only [kwListU] at h
  cases hsent : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hsent, Bool.cond_false] at h
    dsimp only [kwEdgeU] at h
    cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1) &&
        onlyU l q.1 q.2.2.2.2.1 (findWU l q.1 q.2.2.2.2.1) && onlyU l q.2.2.2.2.2 q.2.1 (findWU l q.1 q.2.2.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.2.2.2.2.2) &&
        !(Nat.beq (findWU l q.1 q.2.2.1) (findWU l q.1 q.2.2.2.2.1)))
    · rw [hchk, Bool.cond_false] at h; cases h
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
      obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, _⟩, h3⟩, h4⟩, _⟩, hne⟩ := hchk
      obtain ⟨_, _, oa1⟩ := onlyU_own H h1 t1 t5
      obtain ⟨_, _, oa2⟩ := onlyU_own H h2 t2 t4
      obtain ⟨_, _, ob1⟩ := onlyU_own H h3 t1 t6
      obtain ⟨_, _, ob2⟩ := onlyU_own H h4 t3 t4
      have ee := H.2.2.1 _ _ _ _ (H.2.2.2 _ _ _ _ _ oa1 oa2) (H.2.2.2 _ _ _ _ _ ob1 ob2)
      have heq := W_inj (findWU_lt lt _ _) (findWU_lt lt _ _) ee
      rw [heq, Nat.beq_refl] at hne; exact Bool.noConfusion hne
  · rw [hsent, Bool.cond_true] at h
    dsimp only [kwPolU] at h
    cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
        (Nat.testBit (findWU l q.1 q.2.2.1) q.1 != Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1))
    · rw [hchk, Bool.cond_false] at h; cases h
    · simp only [Bool.and_eq_true, bne_iff_ne] at hchk
      obtain ⟨⟨h1, h2⟩, hdiff⟩ := hchk
      obtain ⟨hp1, _, oa1⟩ := onlyU_own H h1 t1 t5
      obtain ⟨hp2, _, oa2⟩ := onlyU_own H h2 t2 t4
      have v1 := (H.2.1 _ _ _ oa1).2.1
      have v2 := (H.2.1 _ _ _ oa2).2.1
      rw [bit_W] at v1 v2
      exact hdiff (v1.trans v2.symm)
private lemma onlyU_split {l : List Nat} {T p n a : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (hAS : A ⊆ (l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n, own0 v p n → v ∈ (l.map W).toFinset \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v))
    (hcov0 : ∀ p n, bit p (W T) = true → bit n (W T) = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
    (h : onlyU l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64),
      (W a ∈ (l.map W).toFinset \ A ∧ own0 (W a) ⟨p, hp⟩ ⟨n, hn⟩) ∨
      (W a ∈ A ∧ ((bit ⟨p, hp⟩ g = true ∧ bit ⟨n, hn⟩ g = false ∧ ownA (W a) ⟨p, hp⟩ ⟨n, hn⟩) ∨
                  (bit ⟨p, hp⟩ g = false ∧ bit ⟨n, hn⟩ g = true ∧ ownA (W a) ⟨n, hn⟩ ⟨p, hp⟩))) := by
  simp only [onlyU, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  have huniq : ∀ v ∈ (l.map W).toFinset, bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v → v = W a := by
    intro v hv hne
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W, bit_W] at hne
    rcases hl x hx with heq | hxa
    · exact absurd heq hne
    · rw [Nat.eq_of_beq_eq_true hxa]
  rcases hcov0 ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn) with ⟨v, hv⟩ | hg
  · obtain ⟨hvSA, h1, h2⟩ := hval0 v _ _ hv
    have hne : bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v := by rw [h1, h2]; cases pol0 v <;> simp
    have hva : v = W a := huniq v (Finset.mem_sdiff.mp hvSA).1 hne
    subst hva; exact Or.inl ⟨hvSA, hv⟩
  · cases hpg : bit ⟨p, hp⟩ g <;> cases hng : bit ⟨n, hn⟩ g
    · exact absurd (hpg.trans hng.symm) hg
    · obtain ⟨v, hv⟩ := hAg.1 ⟨n, hn⟩ ⟨p, hp⟩ hng hpg
      obtain ⟨hvA, h1, h2⟩ := hAg.2.1 v _ _ hv
      have hne : bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v := by rw [h1, h2]; cases polA v <;> simp
      have hva : v = W a := huniq v (hAS hvA) hne
      subst hva; exact Or.inr ⟨hvA, Or.inr ⟨rfl, rfl, hv⟩⟩
    · obtain ⟨v, hv⟩ := hAg.1 ⟨p, hp⟩ ⟨n, hn⟩ hpg hng
      obtain ⟨hvA, h1, h2⟩ := hAg.2.1 v _ _ hv
      have hne : bit ⟨p, hp⟩ v ≠ bit ⟨n, hn⟩ v := by rw [h1, h2]; cases polA v <;> simp
      have hva : v = W a := huniq v (hAS hvA) hne
      subst hva; exact Or.inr ⟨hvA, Or.inl ⟨rfl, rfl, hv⟩⟩
    · exact absurd (hpg.trans hng.symm) hg
private lemma kwPolU_in_A {l : List Nat} {T a : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (hAS : A ⊆ (l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n, own0 v p n → v ∈ (l.map W).toFinset \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v))
    (hcov0 : ∀ p n, bit p (W T) = true → bit n (W T) = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
    {q : KwD} (hT : kwOK T q = true) (hp : kwPolU l q = some a) : W a ∈ A := by
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, _⟩, t4⟩, t5⟩, _⟩ := hT
  dsimp only [kwPolU] at hp
  cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.1) q.1 != Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1))
  · rw [hchk, Bool.cond_false] at hp; cases hp
  · rw [hchk, Bool.cond_true] at hp
    have ha_eq : a = findWU l q.1 q.2.2.1 := (Option.some.inj hp).symm
    subst ha_eq
    simp only [Bool.and_eq_true, bne_iff_ne] at hchk
    obtain ⟨⟨h1, h2⟩, hdiff⟩ := hchk
    obtain ⟨hp1, _, r1⟩ := onlyU_split hAS hAg hval0 hcov0 h1 t1 t5
    obtain ⟨hp2, _, r2⟩ := onlyU_split hAS hAg hval0 hcov0 h2 t2 t4
    rcases r1 with ⟨hSA1, ho1⟩ | ⟨hA1, _⟩
    · rcases r2 with ⟨_, ho2⟩ | ⟨hA2, _⟩
      · have v1 := (hval0 _ _ _ ho1).2.1
        have v2 := (hval0 _ _ _ ho2).2.1
        rw [bit_W] at v1 v2
        exact False.elim (hdiff (v1.trans v2.symm))
      · exact hA2
    · exact hA1
private lemma kwEdgeU_diff {l : List Nat} {T a b : Nat} {A : Finset Sig} {g : Sig}
    {polA : Sig → Bool} {ownA : Sig → Row → Row → Prop}
    {pol0 : Sig → Bool} {own0 : Sig → Row → Row → Prop}
    (lt : ∀ x ∈ l, x < 2^64)
    (hAS : A ⊆ (l.map W).toFinset)
    (hAg : KWOwnU A g polA ownA)
    (hval0 : ∀ v p n, own0 v p n → v ∈ (l.map W).toFinset \ A ∧ bit p v = pol0 v ∧ bit n v = !(pol0 v))
    (huniq0 : ∀ v w p n, own0 v p n → own0 w p n → v = w)
    (hrect0 : ∀ v p n p' n', own0 v p n → own0 v p' n' → own0 v p n')
    (hcov0 : ∀ p n, bit p (W T) = true → bit n (W T) = false → (∃ v, own0 v p n) ∨ bit p g ≠ bit n g)
    {q : KwD} (hT : kwOK T q = true) (he : kwEdgeU l q = some (a, b)) :
    (W a ∈ A) ↔ (W b ∉ A) := by
  simp only [kwOK, Bool.and_eq_true, Bool.not_eq_true'] at hT
  obtain ⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  dsimp only [kwEdgeU] at he
  cases hchk : (onlyU l q.1 q.2.2.1 (findWU l q.1 q.2.2.1) && onlyU l q.2.2.2.1 q.2.1 (findWU l q.1 q.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.1) q.2.2.2.1) &&
      onlyU l q.1 q.2.2.2.2.1 (findWU l q.1 q.2.2.2.2.1) && onlyU l q.2.2.2.2.2 q.2.1 (findWU l q.1 q.2.2.2.2.1) &&
      (Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.1 == Nat.testBit (findWU l q.1 q.2.2.2.2.1) q.2.2.2.2.2) &&
      !(Nat.beq (findWU l q.1 q.2.2.1) (findWU l q.1 q.2.2.2.2.1)))
  · rw [hchk, Bool.cond_false] at he; cases he
  · rw [hchk, Bool.cond_true] at he
    have ha_eq : a = findWU l q.1 q.2.2.1 := (Prod.mk.inj (Option.some.inj he)).1.symm
    have hb_eq : b = findWU l q.1 q.2.2.2.2.1 := (Prod.mk.inj (Option.some.inj he)).2.symm
    subst ha_eq; subst hb_eq
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, hpa_eq⟩, h3⟩, h4⟩, hpb_eq⟩, hne⟩ := hchk
    have hWne : W (findWU l q.1 q.2.2.1) ≠ W (findWU l q.1 q.2.2.2.2.1) := by
      intro ee; have := W_inj (findWU_lt lt _ _) (findWU_lt lt _ _) ee
      rw [this, Nat.beq_refl] at hne; exact Bool.noConfusion hne
    obtain ⟨hp, hna, ra1⟩ := onlyU_split hAS hAg hval0 hcov0 h1 t1 t5
    obtain ⟨hpa, hn, ra2⟩ := onlyU_split hAS hAg hval0 hcov0 h2 t2 t4
    obtain ⟨_, hnb, rb1⟩ := onlyU_split hAS hAg hval0 hcov0 h3 t1 t6
    obtain ⟨hpb, _, rb2⟩ := onlyU_split hAS hAg hval0 hcov0 h4 t3 t4
    have hA_claim : ∀ (x : Nat) (hxA : W x ∈ A) (hxe : Nat.testBit x q.1 = Nat.testBit x q.2.2.2.1)
        (r1 : (bit ⟨q.1, hp⟩ g = true ∧ bit ⟨q.2.2.1, hna⟩ g = false ∧ ownA (W x) ⟨q.1, hp⟩ ⟨q.2.2.1, hna⟩) ∨
              (bit ⟨q.1, hp⟩ g = false ∧ bit ⟨q.2.2.1, hna⟩ g = true ∧ ownA (W x) ⟨q.2.2.1, hna⟩ ⟨q.1, hp⟩))
        (r2 : (bit ⟨q.2.2.2.1, hpa⟩ g = true ∧ bit ⟨q.2.1, hn⟩ g = false ∧ ownA (W x) ⟨q.2.2.2.1, hpa⟩ ⟨q.2.1, hn⟩) ∨
              (bit ⟨q.2.2.2.1, hpa⟩ g = false ∧ bit ⟨q.2.1, hn⟩ g = true ∧ ownA (W x) ⟨q.2.1, hn⟩ ⟨q.2.2.2.1, hpa⟩)),
        (bit ⟨q.1, hp⟩ g = true ∧ ownA (W x) ⟨q.1, hp⟩ ⟨q.2.1, hn⟩) ∨
        (bit ⟨q.1, hp⟩ g = false ∧ ownA (W x) ⟨q.2.1, hn⟩ ⟨q.1, hp⟩) := by
      intro x _ hxe r1 r2
      rcases r1 with ⟨hpg, _, o1⟩ | ⟨hpg, _, o1⟩ <;> rcases r2 with ⟨_, _, o2⟩ | ⟨_, _, o2⟩
      · exact Or.inl ⟨hpg, hAg.2.2.2 _ _ _ _ _ o1 o2⟩
      · have v1 := (hAg.2.1 _ _ _ o1).2.1; have v2 := (hAg.2.1 _ _ _ o2).2.2
        rw [bit_W] at v1 v2; rw [hxe, v2] at v1; cases polA (W x) <;> simp at v1
      · have v1 := (hAg.2.1 _ _ _ o1).2.2; have v2 := (hAg.2.1 _ _ _ o2).2.1
        rw [bit_W] at v1 v2; rw [hxe, v2] at v1; cases polA (W x) <;> simp at v1
      · exact Or.inr ⟨hpg, hAg.2.2.2 _ _ _ _ _ o2 o1⟩
    constructor
    · intro haA hbA
      rcases ra1 with ⟨hSA, _⟩ | ⟨_, ra1'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 haA
      rcases ra2 with ⟨hSA, _⟩ | ⟨_, ra2'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 haA
      rcases rb1 with ⟨hSA, _⟩ | ⟨_, rb1'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 hbA
      rcases rb2 with ⟨hSA, _⟩ | ⟨_, rb2'⟩
      · exact (Finset.mem_sdiff.mp hSA).2 hbA
      have ha_o := hA_claim _ haA hpa_eq ra1' ra2'
      have hb_o : (bit ⟨q.1, hp⟩ g = true ∧ ownA (W (findWU l q.1 q.2.2.2.2.1)) ⟨q.1, hp⟩ ⟨q.2.1, hn⟩) ∨
                  (bit ⟨q.1, hp⟩ g = false ∧ ownA (W (findWU l q.1 q.2.2.2.2.1)) ⟨q.2.1, hn⟩ ⟨q.1, hp⟩) := by
        rcases rb1' with ⟨hpg, _, o1⟩ | ⟨hpg, _, o1⟩ <;> rcases rb2' with ⟨_, _, o2⟩ | ⟨_, _, o2⟩
        · exact Or.inl ⟨hpg, hAg.2.2.2 _ _ _ _ _ o1 o2⟩
        · have v1 := (hAg.2.1 _ _ _ o1).2.1; have v2 := (hAg.2.1 _ _ _ o2).2.2
          rw [bit_W] at v1 v2; rw [hpb_eq, v2] at v1; cases polA (W (findWU l q.1 q.2.2.2.2.1)) <;> simp at v1
        · have v1 := (hAg.2.1 _ _ _ o1).2.2; have v2 := (hAg.2.1 _ _ _ o2).2.1
          rw [bit_W] at v1 v2; rw [hpb_eq, v2] at v1; cases polA (W (findWU l q.1 q.2.2.2.2.1)) <;> simp at v1
        · exact Or.inr ⟨hpg, hAg.2.2.2 _ _ _ _ _ o2 o1⟩
      rcases ha_o with ⟨hg1, oa⟩ | ⟨hg1, oa⟩ <;> rcases hb_o with ⟨hg2, ob⟩ | ⟨hg2, ob⟩
      · exact hWne (hAg.2.2.1 _ _ _ _ oa ob)
      · rw [hg1] at hg2; cases hg2
      · rw [hg1] at hg2; cases hg2
      · exact hWne (hAg.2.2.1 _ _ _ _ oa ob)
    · intro hbNA
      by_contra haNA
      rcases ra1 with ⟨_, oa1⟩ | ⟨hA, _⟩
      · rcases ra2 with ⟨_, oa2⟩ | ⟨hA, _⟩
        · rcases rb1 with ⟨_, ob1⟩ | ⟨hA, _⟩
          · rcases rb2 with ⟨_, ob2⟩ | ⟨hA, _⟩
            · exact hWne (huniq0 _ _ _ _ (hrect0 _ _ _ _ _ oa1 oa2) (hrect0 _ _ _ _ _ ob1 ob2))
            · exact hbNA hA
          · exact hbNA hA
        · exact haNA hA
      · exact haNA hA
def kwU1 (kwAt : Nat → KwD) (l : List Nat) (e0 e1 e2 : Nat) : Bool :=
  let q0 := kwAt e0
  bif Nat.beq q0.1 q0.2.2.2.2.2 && Nat.beq q0.2.1 q0.2.2.2.2.1 then
    match kwPolU l q0, kwPolU l (kwAt e1), kwEdgeU l (kwAt e2) with
    | some a, some b, some (a', b') => Nat.beq a a' && Nat.beq b b'
    | _, _, _ => false
  else
    match kwEdgeU l q0, kwEdgeU l (kwAt e1), kwEdgeU l (kwAt e2) with
    | some (a, b), some (b', c), some (c', a') => Nat.beq b b' && Nat.beq c c' && Nat.beq a a'
    | _, _, _ => false
theorem kwU1_sound {T k : Nat} {kwAt : Nat → KwD} {l : List Nat}
    (nd : (l.map W).Nodup) (size : l.length = k) (lt : ∀ x ∈ l, x < 2^64)
    {e0 e1 e2 : Nat} (h0 : kwOK T (kwAt e0) = true) (h1 : kwOK T (kwAt e1) = true) (h2 : kwOK T (kwAt e2) = true)
    (h : kwU1 kwAt l e0 e1 e2 = true) : Impossible true (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  have hcard : (l.map W).toFinset.card = k := by rw [List.toFinset_card_of_nodup nd, List.length_map, size]
  have hk_cases : k' + 1 = k ∨ k' = k := by omega
  rcases hk_cases with htight | heq
  ·
    obtain ⟨pol, own, H⟩ := kwTightU run (by omega)
    have hKWS : KWSplitU (l.map W).toFinset (W T) := by
      refine ⟨∅, zero, Finset.empty_subset _, ⟨fun _ => true, fun _ _ _ => False, ?_, ?_, ?_, ?_⟩,
        pol, own, ?_, H.2.2.1, H.2.2.2, ?_⟩
      · intro p n hp _; rw [bit_zero] at hp; cases hp
      · intro _ _ _ h; exact False.elim h
      · intro _ _ _ _ h; exact False.elim h
      · intro _ _ _ _ _ h; exact False.elim h
      · intro v p n ho; obtain ⟨hv, h1, h2⟩ := H.2.1 v p n ho; exact ⟨by simp [hv], h1, h2⟩
      · intro p n hp hn; exact Or.inl (H.1 p n hp hn)
    obtain ⟨A, g, hAS, ⟨polA, ownA, hAg⟩, pol0, own0, hval0, huniq0, hrect0, hcov0⟩ := hKWS
    dsimp only [kwU1] at h
    cases hsent : (Nat.beq (kwAt e0).1 (kwAt e0).2.2.2.2.2 && Nat.beq (kwAt e0).2.1 (kwAt e0).2.2.2.2.1)
    · rw [hsent, Bool.cond_false] at h
      cases r0 : kwEdgeU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some p0 =>
      cases r1 : kwEdgeU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some p1 =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h0 r0
        have d1 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h1 r1
        have d2 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2, ←Nat.eq_of_beq_eq_true h.2] at d2
        tauto
    · rw [hsent, Bool.cond_true] at h
      cases r0 : kwPolU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some a =>
      cases r1 : kwPolU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some b =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have ha := kwPolU_in_A hAS hAg hval0 hcov0 h0 r0
        have hb := kwPolU_in_A hAS hAg hval0 hcov0 h1 r1
        have de := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1, ←Nat.eq_of_beq_eq_true h.2] at de
        tauto
  · obtain ⟨A, g, hAS, ⟨polA, ownA, hAg⟩, pol0, own0, hval0, huniq0, hrect0, hcov0⟩ := kwSplitU_live run (by omega)
    dsimp only [kwU1] at h
    cases hsent : (Nat.beq (kwAt e0).1 (kwAt e0).2.2.2.2.2 && Nat.beq (kwAt e0).2.1 (kwAt e0).2.2.2.2.1)
    · rw [hsent, Bool.cond_false] at h
      cases r0 : kwEdgeU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some p0 =>
      cases r1 : kwEdgeU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some p1 =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have d0 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h0 r0
        have d1 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h1 r1
        have d2 := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1.1] at d1
        rw [←Nat.eq_of_beq_eq_true h.1.2, ←Nat.eq_of_beq_eq_true h.2] at d2
        tauto
    · rw [hsent, Bool.cond_true] at h
      cases r0 : kwPolU l (kwAt e0) with
      | none => rw [r0] at h; cases h
      | some a =>
      cases r1 : kwPolU l (kwAt e1) with
      | none => rw [r0, r1] at h; cases h
      | some b =>
      cases r2 : kwEdgeU l (kwAt e2) with
      | none => rw [r0, r1, r2] at h; cases h
      | some p2 =>
        rw [r0, r1, r2] at h; simp only [Bool.and_eq_true] at h
        have ha := kwPolU_in_A hAS hAg hval0 hcov0 h0 r0
        have hb := kwPolU_in_A hAS hAg hval0 hcov0 h1 r1
        have de := kwEdgeU_diff lt hAS hAg hval0 huniq0 hrect0 hcov0 h2 r2
        rw [←Nat.eq_of_beq_eq_true h.1, ←Nat.eq_of_beq_eq_true h.2] at de
        tauto
def hiM : Nat → Nat
  | 0 => 0x2222222222222222
  | 1 => 0x0c0c0c0c0c0c0c0c
  | 2 => 0x00f000f000f000f0
  | 3 => 0x0000ff000000ff00
  | _ => 0x00000000ffff0000
def loM : Nat → Nat
  | 0 => 0x4444444444444444
  | 1 => 0x3030303030303030
  | 2 => 0x0f000f000f000f00
  | 3 => 0x00ff000000ff0000
  | _ => 0x0000ffff00000000
def keM : Nat → Nat
  | 0 => 0x9999999999999999
  | 1 => 0xc3c3c3c3c3c3c3c3
  | 2 => 0xf00ff00ff00ff00f
  | 3 => 0xff0000ffff0000ff
  | _ => 0xffff00000000ffff
def shM : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.shiftLeft (Nat.land v (hiM i)) (shM i))) (Nat.shiftRight (Nat.land v (loM i)) (shM i))
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts
  decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext
  intro r
  rw [bit_W,bit_rename,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : (Nat.shiftLeft (Nat.land v (hiM i)) (shM i)).testBit r.val = (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      exact Nat.testBit_shiftLeft ..
    have s2 : (Nat.shiftRight (Nat.land v (loM i)) (shM i)).testBit r.val = (Nat.land v (loM i)).testBit (shM i + r.val) := by
      exact Nat.testBit_shiftRight ..
    unfold swapN
    rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
  · change (sig i r).val = r.val - shM i at h3
    rw [h3]
    simp only [] at h1 h2 h4 h5
    rw [h1,h4,h5,decide_eq_true h2]
    simp
  · change (sig i r).val = shM i + r.val at h2
    rw [h2]
    simp only [] at h1 h3 h4
    rw [h1,h4]
    cases hd : decide (shM i ≤ r.val)
    · simp
    · rw [hd,Bool.true_and] at h3
      rw [h3]; simp
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
def sigN : List Nat → Row → Row
  | [], r => r
  | i::l, r => sig i (sigN l r)
theorem rename_comp (f g : Row → Row) (a : Sig) : rename f (rename g a) = rename (fun r => g (f r)) a := by
  apply bit_ext; intro r; rw [bit_rename, bit_rename, bit_rename]
theorem permN_ok (l : List Nat) (hl : l.all (fun i => Nat.blt i 5) = true) :
    (∀ v, W (permN l v) = rename (sigN l) (W v)) ∧ Function.Surjective (sigN l) := by
  induction l with
  | nil =>
    refine ⟨fun v => ?_, fun r => ⟨r, rfl⟩⟩
    apply bit_ext; intro r; rw [bit_rename]; rfl
  | cons i l ih =>
    simp only [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hl
    obtain ⟨ihW, ihS⟩ := ih hl.2
    have hsi : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hl.1⟩ r).2⟩
    refine ⟨fun v => ?_, fun r => by obtain ⟨r1, hr1⟩ := hsi r; obtain ⟨r2, hr2⟩ := ihS r1; exact ⟨r2, by simp [sigN, hr2, hr1]⟩⟩
    change W (permN l (swapN i v)) = rename (sigN (i::l)) (W v)
    rw [ihW (swapN i v), swap_ok i hl.1 v, rename_comp]
    rfl
def symOK (T : Nat) (l : List Nat) : Bool := (l.all fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true] at hT
  obtain ⟨hW, onto⟩ := permN_ok l hT.1
  intro k' hk run
  have r2 := live_rename run (sigN l) onto
  rw [←hW T, Nat.eq_of_beq_eq_true hT.2] at r2
  apply h k' hk
  have : ((s.map (permN l)).map W).toFinset = (s.map W).toFinset.image (rename (sigN l)) := by
    ext v
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, hW]
  rw [this]
  exact r2
abbrev StD := List Nat × List (List Nat)
def picks : List Nat → List (Nat × List Nat)
  | [] => []
  | x::xs => (x,xs) :: (picks xs).map fun p => (p.1,x::p.2)
def pairs : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | x::xs => ((picks xs).map fun p => (x,p.1,p.2)) ++ (pairs xs).map fun p => (p.1,p.2.1,x::p.2.2)
theorem picks_ok {l : List Nat} {a : Nat} (h : a ∈ l) : ∃ p ∈ picks l, p.1 = a ∧ (a::p.2).Perm l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨(a,xs),by simp [picks],rfl,List.Perm.refl _⟩
    · obtain ⟨p,hp,rfl,q⟩ := ih h
      refine ⟨(p.1,x::p.2),?_,rfl,?_⟩
      · simp only [picks,List.mem_cons,List.mem_map]
        exact Or.inr ⟨p,hp,rfl⟩
      · exact (List.Perm.swap x p.1 p.2).trans (q.cons x)
theorem pairs_ok {l : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    ∃ p ∈ pairs l, (p.1::p.2.1::p.2.2).Perm l ∧ ((p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a)) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    have first (c : Nat) (hc : c ∈ xs) : ∃ p ∈ pairs (x::xs), (p.1::p.2.1::p.2.2).Perm (x::xs) ∧ p.1 = x ∧ p.2.1 = c := by
      obtain ⟨p,hp,rfl,q⟩ := picks_ok hc
      refine ⟨(x,p.1,p.2),?_,q.cons x,rfl,rfl⟩
      simp only [pairs,List.mem_append,List.mem_map]
      exact Or.inl ⟨p,hp,rfl⟩
    rcases List.mem_cons.mp ha with rfl | ha2
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact absurd rfl hab
      · obtain ⟨p,h1,h2,h3,h4⟩ := first b hb
        exact ⟨p,h1,h2,Or.inl ⟨h3,h4⟩⟩
    · rcases List.mem_cons.mp hb with e | hb
      · subst e
        obtain ⟨p,h1,h2,h3,h4⟩ := first a ha2
        exact ⟨p,h1,h2,Or.inr ⟨h3,h4⟩⟩
      · obtain ⟨p,hp,q,e⟩ := ih ha2 hb
        refine ⟨(p.1,p.2.1,x::p.2.2),?_,?_,e⟩
        · simp only [pairs,List.mem_append,List.mem_map]
          exact Or.inr ⟨p,hp,rfl⟩
        · exact ((List.Perm.swap x p.2.1 p.2.2).cons p.1).trans ((List.Perm.swap x p.1 _).trans (q.cons x))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def beqL : List Nat → List Nat → Bool
  | [],[] => true
  | x::xs,y::ys => Nat.beq x y && beqL xs ys
  | _,_ => false
theorem beqL_ok {a b : List Nat} (h : beqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons => simp [beqL] at h
  | cons x xs ih => cases b with
    | nil => simp [beqL] at h
    | cons y ys =>
      simp only [beqL,Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1,ih h.2]
def ins (z : Nat) : List Nat → List Nat
  | [] => [z]
  | x::xs => bif Nat.ble z x then z::x::xs else x :: ins z xs
theorem mem_ins {z v : Nat} {l : List Nat} : v ∈ ins z l ↔ v = z ∨ v ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons x xs ih =>
    unfold ins
    cases Nat.ble z x
    · simp only [cond_false,List.mem_cons,ih]
      tauto
    · simp
def kidN (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  ins z (bif ka then ins a (bif kb then ins b rest else rest) else bif kb then ins b rest else rest)
theorem kid_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidN rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v
  cases ka <;> cases kb <;> simp [kidN,kidW,kept,mem_ins] <;> aesop
def keeps : List (Bool × Bool) := [(true,true),(true,false),(false,true),(false,false)]
def bl (b : Bool) : Nat := bif b then 1 else 0
def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | m + 1, i => f i && span f m (i + 1)
theorem span_ok {f : Nat → Bool} : ∀ {m lo : Nat}, span f m lo = true → ∀ i, lo ≤ i → i < lo + m → f i = true
  | 0, _, _, _, h1, h2 => by omega
  | m + 1, lo, h, i, h1, h2 => by
    simp only [span, Bool.and_eq_true] at h
    by_cases he : i = lo
    · subst he; exact h.1
    · exact span_ok h.2 i (by omega) (by omega)
abbrev sp (f : Nat → Bool) (m lo : Nat) : Prop := ∀ j, lo ≤ j → j < lo + m → f j = true
theorem range_split {P : Nat → Prop} {a b c : Nat}
    (h1 : ∀ i, a ≤ i → i < b → P i) (h2 : ∀ i, b ≤ i → i < c → P i) :
    ∀ i, a ≤ i → i < c → P i := fun i ha hc =>
  if h : i < b then h1 i ha h else h2 i (by omega) hc
def mkCutF (u : Bool) (zAt : Nat → SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := zAt c.1
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2) c.2)
structure FTabs where
  nCuts : Nat
  cutAt : Nat → CutV
  posRows : List (Nat × Nat)
  nKws : Nat
  kwAt : Nat → KwD
  nKcs : Nat
  kcAt : Nat → List Nat
  nPerms : Nat
  permAt : Nat → List Nat
def sortN (l : List Nat) : List Nat := l.foldr ins []
theorem mem_sortN {v : Nat} {l : List Nat} : v ∈ sortN l ↔ v ∈ l := by
  induction l with
  | nil => simp [sortN]
  | cons x xs ih =>
    change v ∈ ins x (sortN xs) ↔ _
    rw [mem_ins,ih]
    simp
inductive BTree (α : Type) where
  | l (vs : List α)
  | n (a b : BTree α)
abbrev TL {α : Type} (vs : List α) : BTree α := BTree.l vs
abbrev TN {α : Type} (a b : BTree α) : BTree α := BTree.n a b
def BTree.go {α : Type} : BTree α → Nat → List α
  | .l vs, _ => vs
  | .n a b, k => bif Nat.beq (k % 2) 0 then a.go (k / 2) else b.go (k / 2)
def BTree.get {α : Type} (d : α) (t : BTree α) (i : Nat) : α :=
  (t.go (i / 8)).getD (i % 8) d
def kcCheck (u : Bool) (k : Nat) (kwAt : Nat → KwD) (kd : List Nat) : List Nat → Bool
  | [e0, e1, e2] => Nat.beq kd.length k && (bif u then kwU1 kwAt kd e0 e1 e2 else kwK3 kwAt kd e0 e1 e2)
  | [e0, e1, e2, e3, e4, e5] => !u && Nat.beq (Nat.add kd.length 1) k && kwK4 kwAt kd e0 e1 e2 e3 e4 e5
  | _ => false
def hintOK (u : Bool) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i 2000 then
    Nat.blt i t.nCuts && cutEval u k rest a b z ka kb (t.cutAt i)
  else bif Nat.blt i 10000 then
    let j := i - 2000
    let kd := kidN rest a b z ka kb
    Nat.blt j t.nKws && Nat.beq kd.length (k+1) && (bif u then kwListU kd (t.kwAt j) else kwList kd (t.kwAt j))
  else bif Nat.blt i 30000 then
    let j := i - 10000
    let kd := kidN rest a b z ka kb
    Nat.blt j t.nKcs && kcCheck u k t.kwAt kd (t.kcAt j)
  else
    let code := i - 30000
    let pi := code % t.nPerms
    let nj := code / t.nPerms
    Nat.blt pi t.nPerms && Nat.blt nj nextN &&
      let pl := t.permAt pi
      let kd := kidN rest a b z ka kb
      beqL (bif pl.isEmpty then kd else sortN (kd.map (permN pl))) (nextAt nj)
def unpackW (swAt : Nat → Nat) : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | n + 1, x, acc =>
    let v := x % 4096
    bif Nat.beq v 0 then acc else swAt (v - 1) :: unpackW swAt n (x / 4096) acc
def getW (swAt : Nat → Nat) (p : Nat × Nat) : List Nat :=
  unpackW swAt 5 p.1 (unpackW swAt 5 p.2 [])
def unpackSh1 : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x =>
    let v := x % 4096
    bif Nat.beq v 0 then [] else (v - 1) :: unpackSh1 n (x / 4096)
def takeSh : List Nat → List Nat × List Nat
  | [] => ([], [])
  | w :: ws =>
    let h := unpackSh1 5 w
    bif w.testBit 60 then
      let r := takeSh ws
      (h ++ r.1, r.2)
    else (h, ws)
def unpackSp : List Nat → List (Nat × Nat × Nat)
  | [] => []
  | w :: ws =>
    let v0 := w % 1073741824
    let v1 := (w / 1073741824) % 1073741824
    let h0 := v0 / 2048
    let h1 := v1 / 2048
    let rest := unpackSp ws
    let r1 := bif Nat.beq h1 0 then rest else (v1 % 64, (v1 / 64) % 32, h1 - 1) :: rest
    bif Nat.beq h0 0 then r1 else (v0 % 64, (v0 / 64) % 32, h0 - 1) :: r1
def splitIdx (idx : Nat) : List (Nat × Nat × Nat) → List (Nat × Nat) × List (Nat × Nat × Nat)
  | [] => ([], [])
  | (p, cid, h) :: xs =>
    bif Nat.beq p idx then
      let r := splitIdx idx xs
      ((cid, h) :: r.1, r.2)
    else ([], (p, cid, h) :: xs)
def allPairsIdx (f : Nat × Nat × List Nat → List (Nat × Nat) → Bool) :
    Nat → List (Nat × Nat × List Nat) → List (Nat × Nat × Nat) → Bool
  | _, [], _ => true
  | idx, p :: ps, sp =>
    let r := splitIdx idx sp
    f p r.1 && allPairsIdx f (idx + 1) ps r.2
theorem allPairsIdx_ok {f idx ps sp} (h : allPairsIdx f idx ps sp = true) :
    ∀ p ∈ ps, ∃ hs, f p hs = true := by
  induction ps generalizing idx sp with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    intro p hp
    simp only [allPairsIdx, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨_, h.1⟩
    · exact ih h.2 p hp
def keepsIdx : List (Bool × Bool × Nat) := [(true,true,0),(true,false,1),(false,true,2),(false,false,3)]
def kidOK (u : Bool) (k rlen : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (pCuts : List PCutV) (pRest : List (Nat × Nat × Nat)) (rest : List Nat) (hints : List (Nat × Nat))
    (a b z oBase : Nat) (kk : Bool × Bool × Nat) : Bool :=
  Nat.blt k (Nat.add rlen (Nat.add (bl kk.1) (bl kk.2.1))) ||
  hints.any (fun ch => (Nat.beq ch.1 0 || Nat.beq ch.1 (Nat.add oBase kk.2.2)) &&
    hintOK u k nextN nextAt t rest a b z kk.1 kk.2.1 ch.2) ||
  pCuts.any (pCutEval u k z kk.1 kk.2.1) ||
  pRest.any (fun r => sepFast u r.2.1 r.2.2 a b z kk.1 kk.2.1)
def opsOf (u : Bool) : List Nat := bif u then [0,1,2,3] else [0,1]
def pairOK (u : Bool) (T : Nat) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat) (t : FTabs)
    (shCuts : List CutV) (s : List Nat) (p : Nat × Nat × List Nat) (hints : List (Nat × Nat)) : Bool :=
  let rlen := p.2.2.length
  let pRest := sepPair u T t.posRows p.2.2
  let pCuts := prepCuts u shCuts p.2.2 p.1 p.2.1
  (opsOf u).all fun o =>
    let z := nb o p.1 p.2.1
    mem1 z s || Nat.beq z 0 || Nat.beq z full ||
      let oBase := Nat.add (Nat.mul o 4) 1
      keepsIdx.all (kidOK u k rlen nextN nextAt t pCuts pRest p.2.2 hints p.1 p.2.1 z oBase)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2^64)
  | x::y::l => Nat.blt x y && asc (y::l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2^64 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil =>
      simp only [asc,Nat.blt_eq] at h
      simpa using h
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨?_,i1⟩,?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (by simp))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,?_⟩
  refine nd.map_on ?_
  intro x hx y hy e
  exact W_inj (h2 x hx) (h2 y hy) e
def stOKF (u : Bool) (T : Nat) (t : FTabs) (k : Nat) (nextN : Nat) (nextAt : Nat → List Nat)
    (s : List Nat) (hs : List Nat) : Bool :=
  let sh := takeSh hs
  let shCuts := (sh.1.filter (fun i => Nat.blt i t.nCuts)).map t.cutAt
  asc s && !(mem1 T s) && allPairsIdx (pairOK u T k nextN nextAt t shCuts s) 0 (pairs s) (unpackSp sh.2)
abbrev FTabsP (u : Bool) (R : List Nat) (T : Nat) (t : FTabs) : Prop :=
  (∀ i < t.nCuts, CutP u R T (t.cutAt i)) ∧
  t.posRows.all (posOK T) = true ∧
  (∀ i < t.nKws, kwOK T (t.kwAt i) = true) ∧
  (∀ i < t.nKcs, (t.kcAt i).all (fun e => Nat.blt e t.nKws) = true) ∧
  (∀ i < t.nPerms, symOK T (t.permAt i) = true)
theorem FTabsP.c {u R T t} (h : FTabsP u R T t) : ∀ i < t.nCuts, CutP u R T (t.cutAt i) := h.1
theorem FTabsP.s {u R T t} (h : FTabsP u R T t) : t.posRows.all (posOK T) = true := h.2.1
theorem FTabsP.k {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKws, kwOK T (t.kwAt i) = true := h.2.2.1
theorem FTabsP.kc {u R T t} (h : FTabsP u R T t) : ∀ i < t.nKcs, (t.kcAt i).all (fun e => Nat.blt e t.nKws) = true := h.2.2.2.1
theorem FTabsP.p {u R T t} (h : FTabsP u R T t) : ∀ i < t.nPerms, symOK T (t.permAt i) = true := h.2.2.2.2
def LevelNF (u : Bool) (T k n : Nat) (stAt : Nat → List Nat) : Prop :=
  ∀ j < n, Impossible u (W T) k ((stAt j).map W).toFinset
theorem cutsGoodF {u R T nZ nC} {zAt : Nat → SliceD} {cAt : Nat → Nat × List (Nat × Nat × Nat)}
    (hZ : ∀ i < nZ, SliceN u R T (zAt i))
    (hC : span (fun i => Nat.blt (cAt i).1 nZ) nC 0 = true) :
    ∀ i < nC, CutP u R T (mkCutF u zAt (cAt i)) := by
  intro i hi
  have hlt : (cAt i).1 < nZ := by simpa only [Nat.blt_eq] using span_ok hC i (Nat.zero_le i) (by omega)
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ (cAt i).1 hlt
  have ps : PS u f (roots.map observe) (initPool (zAt (cAt i).1).1 (zAt (cAt i).1).2.2) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok (cAt i).2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  refine ⟨f,roots,bank,dom,nc,?_,b2,lo⟩
  simpa [mkCutF] using b1
theorem stStepF {u R T E t k nextN nextAt s hs} (hB : baseOK T R E = true) (ht : FTabsP u R T t)
    (hn : LevelNF u T k nextN nextAt)
    (h : stOKF u T t k nextN nextAt s hs = true) : Impossible u (W T) (k+1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  simp only [stOKF,Bool.and_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨ha,hT⟩,hz⟩ := h
  obtain ⟨nd,ndW⟩ := asc_nodup ha
  have lt := (asc_ok ha).2
  have hTm : W T ∉ s.map W := by
    intro hm
    obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
    have := W_inj (lt x hx) b.lt e
    subst this
    have : mem1 x s = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
    rw [hT] at this
    exact Bool.noConfusion this
  apply enum_step ndW hTm
  intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
  have hac : a ≠ c := fun h => hab (by rw [h])
  have inOps : ∀ {o : Nat}, allowed u o → o ∈ opsOf u := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · have : o = 0 ∨ o = 1 := by omega
        simpa [opsOf] using this
      · exact Bool.noConfusion h
    · have : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases h with h | ⟨_,h⟩ <;> omega
      simpa [opsOf] using this
  have opk : ∀ {o : Nat}, allowed u o → opOK u o = true := by
    intro o h
    cases u
    · rcases h with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  obtain ⟨p,hp,perm,ho⟩ := pairs_ok ham hcm hac
  obtain ⟨x,hx⟩ := allPairsIdx_ok hz p hp
  have core : ∀ (o : Nat) (ja jb : Bool), allowed u o → W (nb o p.1 p.2.1) = bin d (W a) (W c) →
      (p.2.2.length + (bl ja + bl jb) ≤ k) →
      Impossible u (W T) k (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).toFinset := by
    intro o ja jb ho4 hW hl
    have hf := List.all_eq_true.mp hx o (inOps ho4)
    simp only [Bool.or_eq_true] at hf
    have pm (v : Nat) : v ∈ s ↔ v = p.1 ∨ v = p.2.1 ∨ v ∈ p.2.2 := by
      rw [←perm.mem_iff]
      simp
    rcases hf with ((hf | hf) | hf) | hf
    · exfalso
      obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hf
      apply fresh
      rw [←hW,←Nat.eq_of_beq_eq_true e]
      exact List.mem_map_of_mem hy
    · exfalso
      apply hprop.1
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      rfl
    · exfalso
      apply hprop.2
      rw [←hW,Nat.eq_of_beq_eq_true hf]
      exact W_full
    have hki : ∃ ki, (ja, jb, ki) ∈ keepsIdx := by
      cases ja <;> cases jb
      · exact ⟨3, by simp [keepsIdx]⟩
      · exact ⟨2, by simp [keepsIdx]⟩
      · exact ⟨1, by simp [keepsIdx]⟩
      · exact ⟨0, by simp [keepsIdx]⟩
    obtain ⟨ki, hkim⟩ := hki
    have hk := List.all_eq_true.mp hf (ja, jb, ki) hkim
    simp only [kidOK,Bool.or_eq_true] at hk
    have ndp : ((p.1::p.2.1::p.2.2).map W).Nodup := (perm.map W).nodup_iff.mpr ndW
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
    have nk : (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).Nodup := by
      have n1 := kept_nd jb (W p.2.1) _ ndp.2.2 ndp.2.1
      have n2 : W p.1 ∉ kept jb (W p.2.1) (p.2.2.map W) := by
        cases jb
        · exact ndp.1.2
        · simp only [kept,ite_true,List.mem_cons,not_or]
          exact ndp.1
      refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
      intro hm
      apply fresh
      rw [←hW]
      have sub : W (nb o p.1 p.2.1) ∈ (p.1::p.2.1::p.2.2).map W := by
        rcases mem_kept hm with h | h
        · rw [h]; simp
        · rcases mem_kept h with h | h
          · rw [h]; simp
          · simp [h]
      exact (perm.map W).mem_iff.mp sub
    rcases hk with ((hk | hk) | hk) | hk
    · exfalso
      rw [Nat.blt_eq] at hk
      have : k < p.2.2.length + (bl ja + bl jb) := hk
      omega
    · obtain ⟨ch,_,hch⟩ := List.any_eq_true.mp hk
      have hi := (Bool.and_eq_true _ _ |>.mp hch).2
      let i := ch.2
      change hintOK u k nextN nextAt t p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb i = true at hi
      unfold hintOK at hi
      have sub : ∀ x ∈ kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb, x < 2^64 := by
        intro x hx
        have hx' : x = nb o p.1 p.2.1 ∨ x ∈ s := by
          unfold kidN at hx
          rw [mem_ins] at hx
          rcases hx with hx | hx
          · exact Or.inl hx
          · right
            rw [pm]
            cases ja <;> cases jb <;> simp only [Bool.cond_true,Bool.cond_false,mem_ins] at hx <;> tauto
        rcases hx' with rfl | hx'
        · have l1 : p.1 < 2^64 := lt _ ((pm _).mpr (Or.inl rfl))
          have l2 : p.2.1 < 2^64 := lt _ ((pm _).mpr (Or.inr (Or.inl rfl)))
          have la : Nat.land p.1 p.2.1 < 2^64 := Nat.lt_of_le_of_lt (Nat.and_le_left) l1
          unfold nb
          cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
            first | exact la | exact Nat.or_lt_two_pow l1 l2 | exact Nat.xor_lt_two_pow l1 la | exact Nat.xor_lt_two_pow l2 la
        · exact lt x hx'
      have nd' : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).Nodup := by
        apply List.dedup_eq_self.mp
        apply (List.dedup_sublist _).eq_of_length
        have c1 : ((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map W).toFinset.card = (kidW p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).length := by
          rw [kid_fin,List.toFinset_card_of_nodup nk]
        rw [List.card_toFinset] at c1
        rw [c1,List.length_map]
        have il : ∀ (z : Nat) (l : List Nat), (ins z l).length = l.length + 1 := by
          intro z l
          induction l with
          | nil => rfl
          | cons x xs ih =>
            unfold ins
            cases Nat.ble z x
            · rw [Bool.cond_false,List.length_cons,ih,List.length_cons]
            · rfl
        unfold kidN kidW
        cases ja <;> cases jb <;> simp [kept,il]
      cases h1 : Nat.blt i 2000
      · rw [h1,Bool.cond_false] at hi
        cases h2 : Nat.blt i 10000
        · rw [h2,Bool.cond_false] at hi
          cases h3 : Nat.blt i 30000
          · rw [h3,Bool.cond_false] at hi
            simp only [Bool.and_eq_true, Nat.blt_eq] at hi
            obtain ⟨⟨hpi, hnj⟩, he⟩ := hi
            rw [←kid_fin]
            cases hpl : (t.permAt ((i - 30000) % t.nPerms)).isEmpty
            · rw [hpl, Bool.cond_false] at he
              apply perm_sound (t.permAt ((i - 30000) % t.nPerms)) (ht.p _ hpi)
              have : (((kidN p.2.2 p.1 p.2.1 (nb o p.1 p.2.1) ja jb).map (permN (t.permAt ((i - 30000) % t.nPerms)))).map W).toFinset = ((nextAt ((i - 30000) / t.nPerms)).map W).toFinset := by
                rw [←beqL_ok he]
                ext v
                simp only [List.mem_toFinset,List.mem_map,mem_sortN]
              rw [this]
              exact hn _ hnj
            · rw [hpl, Bool.cond_true] at he
              rw [beqL_ok he]
              exact hn _ hnj
          · rw [h3,Bool.cond_true] at hi
            simp only [Bool.and_eq_true, Nat.blt_eq] at hi
            obtain ⟨hlt_kc, hkc⟩ := hi
            have hall := List.all_eq_true.mp (ht.kc _ hlt_kc)
            rw [←kid_fin]
            cases hkl : t.kcAt (i - 10000) with
            | nil => rw [hkl] at hkc; cases hkc
            | cons e0 l1 =>
              cases l1 with
              | nil => rw [hkl] at hkc; cases hkc
              | cons e1 l2 =>
                cases l2 with
                | nil => rw [hkl] at hkc; cases hkc
                | cons e2 l3 =>
                  cases l3 with
                  | nil =>
                    rw [hkl] at hkc hall
                    simp only [kcCheck, Bool.and_eq_true] at hkc
                    have sz := Nat.eq_of_beq_eq_true hkc.1
                    have he0 := ht.k e0 (Nat.blt_eq.mp (hall e0 (by simp)))
                    have he1 := ht.k e1 (Nat.blt_eq.mp (hall e1 (by simp)))
                    have he2 := ht.k e2 (Nat.blt_eq.mp (hall e2 (by simp)))
                    cases u
                    · exact kwK3_sound nd' sz sub he0 he1 he2 hkc.2
                    · exact kwU1_sound nd' sz sub he0 he1 he2 hkc.2
                  | cons e3 l4 =>
                    cases l4 with
                    | nil => rw [hkl] at hkc; cases hkc
                    | cons e4 l5 =>
                      cases l5 with
                      | nil => rw [hkl] at hkc; cases hkc
                      | cons e5 l6 =>
                        cases l6 with
                        | nil =>
                          rw [hkl] at hkc hall
                          simp only [kcCheck, Bool.and_eq_true, Bool.not_eq_true'] at hkc
                          obtain ⟨⟨hu, hlen⟩, hk4⟩ := hkc
                          have sz := Nat.eq_of_beq_eq_true hlen
                          have he0 := ht.k e0 (Nat.blt_eq.mp (hall e0 (by simp)))
                          have he1 := ht.k e1 (Nat.blt_eq.mp (hall e1 (by simp)))
                          have he2 := ht.k e2 (Nat.blt_eq.mp (hall e2 (by simp)))
                          have he3 := ht.k e3 (Nat.blt_eq.mp (hall e3 (by simp)))
                          have he4 := ht.k e4 (Nat.blt_eq.mp (hall e4 (by simp)))
                          have he5 := ht.k e5 (Nat.blt_eq.mp (hall e5 (by simp)))
                          subst hu
                          exact kwK4_sound nd' sz sub he0 he1 he2 he3 he4 he5 hk4
                        | cons _ _ => rw [hkl] at hkc; cases hkc
        · rw [h2,Bool.cond_true] at hi
          simp only [Bool.and_eq_true, Nat.blt_eq] at hi
          obtain ⟨⟨hlt_kw, hlen⟩, hkw⟩ := hi
          rw [←kid_fin]
          have sz := Nat.eq_of_beq_eq_true hlen
          cases u
          · exact kw_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
          · exact kwU0_sound nd' sz sub (t.kwAt (i - 2000)) (ht.k _ hlt_kw) hkw
      · rw [h1,Bool.cond_true] at hi
        simp only [Bool.and_eq_true, Nat.blt_eq] at hi
        exact cut_sound (ht.c _ hi.1) (opk ho4) nk hi.2
    · obtain ⟨c, hc, hce⟩ := pCutEval_sound hk
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
      have hlt : i < t.nCuts := Nat.blt_eq.mp (List.mem_filter.mp hi).2
      exact cut_sound (ht.c i hlt) (opk ho4) nk hce
    · exact sepFast_sound b.lt ht.s hk
  have rp : (((s.map W).erase (W a)).erase (W c)).Perm (p.2.2.map W) := by
    have e : (W a :: W c :: p.2.2.map W).Perm (s.map W) := by
      rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact perm.map W
      · exact (List.Perm.swap _ _ _).trans (perm.map W)
    have e1 := e.erase (W a)
    rw [List.erase_cons_head] at e1
    have e2 := e1.erase (W c)
    rw [List.erase_cons_head] at e2
    exact e2.symm
  have lenr : (((s.map W).erase (W a)).erase (W c)).length = p.2.2.length := by
    rw [rp.length_eq,List.length_map]
  have fits : p.2.2.length + (bl ka + bl kb) ≤ k := by
    have h := hlen
    unfold childTwo at h
    cases ka <;> cases kb <;> simp [kept,lenr] at h <;> simp [bl] <;> omega
  rw [Nat.add_sub_cancel]
  rcases ho with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have r := core d ka kb hd (W_nb _ _ _) fits
    have e : (childTwo (s.map W) (W p.1) (W p.2.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb d p.1 p.2.1) ka kb).toFinset := by
      unfold childTwo kidW
      rw [W_nb]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff]
    rw [e]
    exact r
  · have hfl := flip_flip hd
    have r := core (flipOp d) kb ka hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) (by omega)
    have e : (childTwo (s.map W) (W p.2.1) (W p.1) d ka kb).toFinset = (kidW p.2.2 p.1 p.2.1 (nb (flipOp d) p.1 p.2.1) kb ka).toFinset := by
      unfold childTwo kidW
      rw [W_nb,bin_flip hd]
      ext v
      cases ka <;> cases kb <;> simp [kept,rp.mem_iff] <;> tauto
    rw [e]
    exact r
theorem levelStepF {u R T E t k nextN nextAt curN} {curSt : Nat → List Nat} {curH : Nat → List Nat}
    (hB : baseOK T R E = true) (ht : FTabsP u R T t)
    (hI : LevelNF u T k nextN nextAt)
    (h : ∀ j, 0 ≤ j → j < curN → stOKF u T t k nextN nextAt (curSt j) (curH j) = true) :
    LevelNF u T (k+1) curN curSt :=
  fun j hj => stStepF hB ht hI (h j (Nat.zero_le j) hj)
theorem lowSearchF {u R T E K curN} {curSt : Nat → List Nat} (hB : baseOK T R E = true)
    (hI : LevelNF u T K curN curSt) (h0 : 0 < curN) (heq : beqL (curSt 0) (R.map xN) = true) :
    LowN u R T (K+1) := by
  apply lowOf hB
  have h := hI 0 h0
  rw [beqL_ok heq] at h
  simpa only [rootsW,List.map_map,Function.comp_def] using h

noncomputable def swT : BTree Nat := TN (TN (TN (TN (TN (
  TL [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0x8888888888888888,0xcc00cc00cc00cc00,0xffff0000ffff0000,0x4400440044004400]) (
  TL [0xffccccccffcccccc,0xfcccccccfccccccc,0xfaaafaaaaaaaaaaa,0xfcccfccccccccccc,0xf0f0f0f0f0f00000,0xfcfcfcfcfcfccccc,0xc8c88888c8c88888,0xfe00ee00fe00ee00])) (TN (
  TL [0xffaaffaaaaaaaaaa,0xffccffcccccccccc,0xa0a0a0a0a0a0a0a0,0xeee0eae0eee0eae0,0xf000a000f000a000,0xeeee0000eeee0000,0xff888888ff888888,0xff88ff8888888888]) (
  TL [0xececececa0a0a0a0,0xfafaf0f0aaaa0000,0xffa0ffa0a0a0a0a0,0xfafac8c8fafac8c8,0xfcfcececfcfcecec,0xc8c8c8c800000000,0xffffaa00ffffaa00,0xfafafafaf0f0f0f0]))) (TN (TN (
  TL [0x3300330033003300,0xfefefefeeeeeeeee,0x3232323222222222,0x5454545444444444,0x3322332222222222,0x5050505050505050,0x5500550055005500,0x1010101010101010]) (
  TL [0xf0f0a0a0f0f0a0a0,0xf0f0f0f0a0a0a0a0,0xff00ff00aa00aa00,0xf0f0c0c0f0f0c0c0,0xfcfcfcfc00000000,0xf0f0f0f0c0c0c0c0,0xe000e000e000e000,0xe0e00000e0e00000])) (TN (
  TL [0xfff0f0f0ff000000,0xfafafafa88888888,0xf8f88888f8f88888,0xf8f8f8f888888888,0xfff88888fff88888,0xfff8fff888888888,0xffffaaaaffffaaaa,0xffffffffaaaaaaaa]) (
  TL [0xffffff00ffffff00,0xffffffffff00ff00,0xa000a000a000a000,0xa0a00000a0a00000,0xa0a0a0a000000000,0xcccccccc00000000,0xaa00aa0000000000,0xffffffffcccc0000])))) (TN (TN (TN (
  TL [0xe0e0e0e0e0e0e0e0,0x2222222222222222,0xf0e0e0e0f0e0e0e0,0xffaaaaaaffaaaaaa,0xffffffff00000000,0x1111ffff00000000,0xee00ee00ee00ee00,0xff000000ff000000]) (
  TL [0xfefefafacccc0000,0xffffc8c8ffff0000,0xfaf0faf0faf0faf0,0xffaa0000ffaa0000,0xc0c0c0c0c0c0c0c0,0xea00ea00ea00ea00,0xffffffffeaea0000,0xff00ea00ff00ea00])) (TN (
  TL [0xf0e0f0e0f0e0f0e0,0xeee0eee0eee0eee0,0xffffeaeaffff0000,0xfe00fe00ee00ee00,0xfaaaaaaafaaaaaaa,0xfff0faf0fff0faf0,0xffffaaaaffff0000,0xffffffffeeee0000]) (
  TL [0xfcfcf0f0cccc0000,0xcccc0000cccc0000,0xfcfcfcfcfcfc0000,0xfcf0cc00fcf0cc00,0xfafafafafafaaaaa,0xfff0fff0fff0ff00,0xffccffccffcccccc,0xa8a88888a8a88888]))) (TN (TN (
  TL [0x3030303030303030,0xaaaa0000aaaa0000,0xdcdcdcdcdcdcdcdc,0xaa00ff00aa00ff00,0x5555000055550000,0x50f050f050f050f0,0x55005500ff00ff00,0xaa00aa00aa00aa00]) (
  TL [0xeeeeee00eeeeee00,0xffeeffeeeeeeeeee,0xeeeeeeeeee00ee00,0xffa0ffa0ffa0ffa0,0xffffa0a0ffffa0a0,0xffffffffa0a0a0a0,0xffffececffffecec,0xffffffffecececec])) (
  TL [0xfafafafaeaeaeaea,0xf000f000f000f000,0xfefefefecccccccc,0xeaeaeaea00000000,0xfffffafaffff0000,0xfafafafafafa0000,0xfaf0aa00faf0aa00,0xfaf0faf0aa00aa00])))) (TN (TN (TN (TN (
  TL [0x8888cccc8888cccc,0xeeaaeeaaeeaaeeaa,0x4444444444444444,0xfcfcfcfcfcfcfcfc,0xffccffccffccffcc,0xfff0fff0fff0fff0,0xffaaffaaffaaffaa,0xeeeeeeeeeeeeeeee]) (
  TL [0xc8c8c8c888888888,0xeaeaeaeaaaaaaaaa,0xf0e0f0e0e0e0e0e0,0xff00ff00ff000000,0xfafafafaaaaa0000,0xeaeaeaeaeaeaeaea,0xffffffffaaaa0000,0xfff0fff0aaa00000])) (TN (
  TL [0xfafafafa00000000,0xff00aa00ff00aa00,0xfefefafaeeee0000,0xf0f0e0e0f0f0e0e0,0xfafaeaea00000000,0xff00ee00ff00ee00,0xf0f0f0f0e0e0e0e0,0xff00ff00ee00ee00]) (
  TL [0xeecceecccccccccc,0xeaeaeaeac0c0c0c0,0xfcfcfcfca8a8a8a8,0xfcfcfcfcecececec,0xffaaffaaffaa0000,0xe0e0a0a0e0e0a0a0,0xffffeaeaffffeaea,0xffffffffeaeaeaea]))) (TN (TN (
  TL [0x1100110011001100,0xf0f00000f0f00000,0xf0f0f0f000000000,0xff00ff0000000000,0xdd00dd00dd00dd00,0xecececececececec,0x5555ffff00000000,0x5500ff005500ff00]) (
  TL [0xe0e0e0e000000000,0xfefefefefefefefe,0xee00ee0000000000,0xffeeffeeffeeffee,0xf0000000f0000000,0xf000f00000000000,0xfefeeeeefefeeeee,0xeeeee0e0eeeee0e0])) (TN (
  TL [0xffffccccffffcccc,0xffffffffcccccccc,0xfafafafac8c8c8c8,0xfafafafafafafafa,0xfafaeaeafafaeaea,0xffffeeeeffffeeee,0xffffeeee00000000,0xffffffffeeeeeeee]) (
  TL [0xa8a8a8a8a8a8a8a8,0xaaaaa0a0aaaaa0a0,0xaaaaaa00aaaaaa00,0xaaaaaaaaaa00aa00])))) (TN (TN (TN (
  TL [0xfafaaaaafafaaaaa,0xfcfcccccfcfccccc,0xe0eeeee0e0eeeee,0xfafafafaaaaaaaaa,0xfcfcfcfccccccccc,0xeeeeee00eeeeee,0xf2f2f2f222222222,0xeecceecceecceecc]) (
  TL [0xffffeaea00000000,0xeaeaeaeaeaeac0c0,0xaaa0aaa0aaa0aaa0,0xffaaaaaa00000000,0xfff0fff0fff00000,0xf0c0c0c0f0c0c0c0,0xffff8888ffff8888,0xffffffff88888888])) (TN (
  TL [0xfefe0000eeee0000,0xfff0aaa0fff00000,0xeac0eac0eac0eac0,0xeaeaeaeaeaea0000,0xeeeceeeceeeceeec,0xffffffffffff0000,0xfff00000fff00000,0xfff0f0f0fff00000]) (
  TL [0xeeeeececeeeeecec,0xfa00fa00aa00aa00,0xf0a0a0a0f0a0a0a0,0xa8a8a8a888888888,0xeeeeeecceeeeeecc,0xf0c0f0c0c0c0c0c0,0xeeeeeeeeeecceecc,0xfffff0f0fffff0f0]))) (TN (TN (
  TL [0xddccddccddccddcc,0x5500550000000000,0xaa00aa00ff00ff00,0xbabababababababa,0xcc00ff00cc00ff00,0xbbaabbaabbaabbaa,0x3300330000000000,0xcc00cc00ff00ff00]) (
  TL [0xffff000000000000,0xeccceccceccceccc,0xfafaf0f0fafaf0f0,0xffaaff00ffaaff00,0xececccccececcccc,0xececececcccccccc,0xeaeac0c0eaeac0c0,0xeeeeaaaaeeeeaaaa])) (
  TL [0xaa88aa88aa88aa88,0xff00ff00cc00cc00,0xffe0ffe0ffe0ffe0,0xfe00fe00fe00fe00,0xfefe0000fefe0000,0xfefefefe00000000,0xffee0000ffee0000,0xffeeffee00000000]))))
noncomputable def swAt (i : Nat) : Nat := swT.get 0 i

def s10_T : Nat := 0xe8e8e8e8e8e8e8e8
def s10_R : List Nat := [0, 1, 2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s10_Y : ∀ i < 0, SliceN true s10_R s10_T (s10_zAt i) := by omega
noncomputable def s10_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s10_cutAt (i : Nat) : CutV := mkCutF true s10_zAt (s10_cAt i)
noncomputable def s10_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s10_kcAt (_ : Nat) : List Nat := []
def s10_permAt (_ : Nat) : List Nat := []
noncomputable def s10_t : FTabs := ⟨0, s10_cutAt, [(3,8),(5,32),(6,64)], 0, s10_kwAt, 0, s10_kcAt, 0, s10_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s10_W : FTabsP true s10_R s10_T s10_t :=
  ⟨cutsGoodF s10_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s10_T (s10_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s10_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s10_T (s10_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s10_st2 (_ : Nat) : List Nat := []
theorem s10_I2 : LevelNF true s10_T 2 0 s10_st2 := by intro j hj; omega
noncomputable def s10_stT3 : BTree (Nat × Nat) := 
  TL [(50339841,0)]
noncomputable def s10_st3 (i : Nat) : List Nat := getW swAt (s10_stT3.get (0,0) i)
noncomputable def s10_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s10_h3 (i : Nat) : List Nat := s10_hT3.get [] i
noncomputable def s10_chk3 (j : Nat) : Bool := stOKF true s10_T s10_t 2 0 s10_st2 (s10_st3 j) (s10_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s10_C3 : sp s10_chk3 1 0 := span_ok (by decide +kernel)
theorem s10_I3 : LevelNF true s10_T 3 1 s10_st3 := levelStepF s10_B s10_W s10_I2 s10_C3
theorem s10_L : LowN true s10_R s10_T 4 := lowSearchF s10_B s10_I3 (by omega) (by decide +kernel)

def s9_T : Nat := 0xe8a8e8a8e8a8e8a8
def s9_R : List Nat := [0, 1, 2, 3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
theorem s9_S0 : SliceN true s9_R s9_T (0xff00ff00ff00ff00,4,[0, 1, 2]) := mkSlice (w:=8) s9_B s10_B s10_L (by decide +kernel)
def s9_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff00,4,[0,1,2])
  | _ => (0,0,[])
theorem s9_Y : ∀ i < 1, SliceN true s9_R s9_T (s9_zAt i) := by
  intro i hi; interval_cases i
  · exact s9_S0
noncomputable def s9_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s9_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s9_cT.get (0,[]) i
noncomputable def s9_cutAt (i : Nat) : CutV := mkCutF true s9_zAt (s9_cAt i)
noncomputable def s9_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s9_kcAt (_ : Nat) : List Nat := []
def s9_permAt (_ : Nat) : List Nat := []
noncomputable def s9_t : FTabs := ⟨1, s9_cutAt, [(3,8),(5,32),(14,16384),(11,2048),(13,8192)], 0, s9_kwAt, 0, s9_kcAt, 0, s9_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s9_W : FTabsP true s9_R s9_T s9_t :=
  ⟨cutsGoodF s9_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s9_T (s9_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s9_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s9_T (s9_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s9_st3 (_ : Nat) : List Nat := []
theorem s9_I3 : LevelNF true s9_T 3 0 s9_st3 := by intro j hj; omega
noncomputable def s9_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s9_st4 (i : Nat) : List Nat := getW swAt (s9_stT4.get (0,0) i)
noncomputable def s9_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s9_h4 (i : Nat) : List Nat := s9_hT4.get [] i
noncomputable def s9_chk4 (j : Nat) : Bool := stOKF true s9_T s9_t 3 0 s9_st3 (s9_st4 j) (s9_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s9_C4 : sp s9_chk4 1 0 := span_ok (by decide +kernel)
theorem s9_I4 : LevelNF true s9_T 4 1 s9_st4 := levelStepF s9_B s9_W s9_I3 s9_C4
theorem s9_L : LowN true s9_R s9_T 5 := lowSearchF s9_B s9_I4 (by omega) (by decide +kernel)

def s17_T : Nat := 0xe8a8a800e8a8a800
def s17_R : List Nat := [0, 1, 2, 3, 4]
def s17_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,3,19)]
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
theorem s17_S0 : SliceN true s17_R s17_T (0xcccccccccccccccc,5,[0, 3, 4, 2]) := mkSlice (w:=2) s17_B s9_B s9_L (by decide +kernel)
theorem s17_S1 : SliceN true s17_R s17_T (0xc0c0c0c0c0c0c0c0,4,[0, 3, 4]) := mkSlice (w:=6) s17_B s10_B s10_L (by decide +kernel)
theorem s17_S2 : SliceN true s17_R s17_T (0xff00ff00ff00ff00,5,[0, 1, 2, 4]) := mkSlice (w:=8) s17_B s9_B s9_L (by decide +kernel)
theorem s17_S3 : SliceN true s17_R s17_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s17_B s9_B s9_L (by decide +kernel)
theorem s17_S4 : SliceN true s17_R s17_T (0xff000000ff000000,4,[0, 1, 2]) := mkSlice (w:=24) s17_B s10_B s10_L (by decide +kernel)
def s17_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,5,[0,3,4,2])
  | 1 => (0xc0c0c0c0c0c0c0c0,4,[0,3,4])
  | 2 => (0xff00ff00ff00ff00,5,[0,1,2,4])
  | 3 => (0xffff0000ffff0000,5,[0,1,2,3])
  | 4 => (0xff000000ff000000,4,[0,1,2])
  | _ => (0,0,[])
theorem s17_Y : ∀ i < 5, SliceN true s17_R s17_T (s17_zAt i) := by
  intro i hi; interval_cases i
  · exact s17_S0
  · exact s17_S1
  · exact s17_S2
  · exact s17_S3
  · exact s17_S4
noncomputable def s17_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
noncomputable def s17_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s17_cT.get (0,[]) i
noncomputable def s17_cutAt (i : Nat) : CutV := mkCutF true s17_zAt (s17_cAt i)
noncomputable def s17_kwT : BTree KwD := 
  TL [(30,3,22,11,14,19),(13,26,9,30,12,27),(11,28,10,29,9,30),(30,9,28,11,26,13),(13,22,12,23,5,30),(19,28,18,29,17,30),(19,14,18,15,3,30),(30,5,22,13,14,21)]
noncomputable def s17_kwAt (i : Nat) : KwD := s17_kwT.get (0,0,0,0,0,0) i
noncomputable def s17_kcT : BTree (List Nat) := 
  TL [[1,2,3]]
noncomputable def s17_kcAt (i : Nat) : List Nat := s17_kcT.get [] i
def s17_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3]
  | 2 => [1]
  | 3 => [1,3]
  | 4 => [2,3,1,2]
  | 5 => [2,3,1,2,1]
  | 6 => [1,2,3,1,2]
  | 7 => [1,2,3,1,2,1]
  | _ => []
noncomputable def s17_t : FTabs := ⟨5, s17_cutAt, [(13,8192),(11,2048),(19,524288),(30,0x40000000),(21,2097152),(15,32768),(27,0x8000000)], 8, s17_kwAt, 1, s17_kcAt, 8, s17_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_W : FTabsP true s17_R s17_T s17_t :=
  ⟨cutsGoodF s17_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s17_T (s17_kwAt j)) 8 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s17_kcAt j).all (fun e => Nat.blt e 8)) 1 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s17_T (s17_permAt j)) 8 0 = true) i (Nat.zero_le i) hi⟩
def s17_st4 (_ : Nat) : List Nat := []
theorem s17_I4 : LevelNF true s17_T 4 0 s17_st4 := by intro j hj; omega
noncomputable def s17_stT5 : BTree (Nat × Nat) := 
  TL [(0x4003006001005,7),(0x4003002001008,7),(0x4003002001009,7),(0x400300a002001,7)]
noncomputable def s17_st5 (i : Nat) : List Nat := getW swAt (s17_stT5.get (0,0) i)
noncomputable def s17_hT5 : BTree (List Nat) := 
  TL [[8195],[],[2,4101122],[0x4001002003,0xfa442c03eb909]]
noncomputable def s17_h5 (i : Nat) : List Nat := s17_hT5.get [] i
noncomputable def s17_chk5 (j : Nat) : Bool := stOKF true s17_T s17_t 4 0 s17_st4 (s17_st5 j) (s17_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_C5 : sp s17_chk5 4 0 := span_ok (by decide +kernel)
theorem s17_I5 : LevelNF true s17_T 5 4 s17_st5 := levelStepF s17_B s17_W s17_I4 s17_C5
noncomputable def s17_stT6 : BTree (Nat × Nat) := 
  TL [(0x4003002001005,7),(0x400300200100b,7),(0x4003002006001,7)]
noncomputable def s17_st6 (i : Nat) : List Nat := getW swAt (s17_stT6.get (0,0) i)
noncomputable def s17_hT6 : BTree (List Nat) := 
  TL [[0x4003002001,0xfa2e0803e8801,0xfaa30c1388c02,0xfa601003eb3c3,0xea6232803e8b85,61444299],[0x4003001002,0xea7230c03e8801,0xea743103aa3bc3,0xfa20143aa43c4],[0x5002003001,0xea9260003ea880,0xea72e0003ec280,0xea6a20c3a98881]]
noncomputable def s17_h6 (i : Nat) : List Nat := s17_hT6.get [] i
noncomputable def s17_chk6 (j : Nat) : Bool := stOKF true s17_T s17_t 5 4 s17_st5 (s17_st6 j) (s17_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_C6 : sp s17_chk6 3 0 := span_ok (by decide +kernel)
theorem s17_I6 : LevelNF true s17_T 6 3 s17_st6 := levelStepF s17_B s17_W s17_I5 s17_C6
noncomputable def s17_stT7 : BTree (Nat × Nat) := 
  TL [(0x7004003002001,0)]
noncomputable def s17_st7 (i : Nat) : List Nat := getW swAt (s17_stT7.get (0,0) i)
noncomputable def s17_hT7 : BTree (List Nat) := 
  TL [[0x5004003001002,0xea72d003a98840,0xea76d043a99841,0xea7ad083a9a842,0xea7cd0c3a9b043,0xea841183aa0845,0xea881203aa1847]]
noncomputable def s17_h7 (i : Nat) : List Nat := s17_hT7.get [] i
noncomputable def s17_chk7 (j : Nat) : Bool := stOKF true s17_T s17_t 6 3 s17_st6 (s17_st7 j) (s17_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s17_C7 : sp s17_chk7 1 0 := span_ok (by decide +kernel)
theorem s17_I7 : LevelNF true s17_T 7 1 s17_st7 := levelStepF s17_B s17_W s17_I6 s17_C7
theorem s17_L : LowN true s17_R s17_T 8 := lowSearchF s17_B s17_I7 (by omega) (by decide +kernel)

def s12_T : Nat := 0xe888e888e888e888
def s12_R : List Nat := [0, 1, 2, 3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
theorem s12_S0 : SliceN true s12_R s12_T (0xf0f0f0f0f0f0f0f0,4,[0, 1, 3]) := mkSlice (w:=4) s12_B s10_B s10_L (by decide +kernel)
def s12_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f0,4,[0,1,3])
  | _ => (0,0,[])
theorem s12_Y : ∀ i < 1, SliceN true s12_R s12_T (s12_zAt i) := by
  intro i hi; interval_cases i
  · exact s12_S0
noncomputable def s12_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s12_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s12_cT.get (0,[]) i
noncomputable def s12_cutAt (i : Nat) : CutV := mkCutF true s12_zAt (s12_cAt i)
noncomputable def s12_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s12_kcAt (_ : Nat) : List Nat := []
def s12_permAt (_ : Nat) : List Nat := []
noncomputable def s12_t : FTabs := ⟨1, s12_cutAt, [(3,8),(13,8192),(14,16384),(7,128),(11,2048)], 0, s12_kwAt, 0, s12_kcAt, 0, s12_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s12_W : FTabsP true s12_R s12_T s12_t :=
  ⟨cutsGoodF s12_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s12_T (s12_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s12_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s12_T (s12_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s12_st3 (_ : Nat) : List Nat := []
theorem s12_I3 : LevelNF true s12_T 3 0 s12_st3 := by intro j hj; omega
noncomputable def s12_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s12_st4 (i : Nat) : List Nat := getW swAt (s12_stT4.get (0,0) i)
noncomputable def s12_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s12_h4 (i : Nat) : List Nat := s12_hT4.get [] i
noncomputable def s12_chk4 (j : Nat) : Bool := stOKF true s12_T s12_t 3 0 s12_st3 (s12_st4 j) (s12_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s12_C4 : sp s12_chk4 1 0 := span_ok (by decide +kernel)
theorem s12_I4 : LevelNF true s12_T 4 1 s12_st4 := levelStepF s12_B s12_W s12_I3 s12_C4
theorem s12_L : LowN true s12_R s12_T 5 := lowSearchF s12_B s12_I4 (by omega) (by decide +kernel)

def s1_T : Nat := 0xe888a080e888a080
def s1_R : List Nat := [0, 1, 2, 3, 4]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
theorem s1_S0 : SliceN true s1_R s1_T (0xcccccccccccccccc,5,[0, 2, 4, 3]) := mkSlice (w:=2) s1_B s9_B s9_L (by decide +kernel)
theorem s1_S1 : SliceN true s1_R s1_T (0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s1_B s9_B s9_L (by decide +kernel)
theorem s1_S2 : SliceN true s1_R s1_T (0xff00ff00ff00ff00,5,[0, 2, 1, 4]) := mkSlice (w:=8) s1_B s12_B s12_L (by decide +kernel)
theorem s1_S3 : SliceN true s1_R s1_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s1_B s12_B s12_L (by decide +kernel)
def s1_zAt : Nat → SliceD
  | 0 => (0xcccccccccccccccc,5,[0,2,4,3])
  | 1 => (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
  | 2 => (0xff00ff00ff00ff00,5,[0,2,1,4])
  | 3 => (0xffff0000ffff0000,5,[0,1,2,3])
  | _ => (0,0,[])
theorem s1_Y : ∀ i < 4, SliceN true s1_R s1_T (s1_zAt i) := by
  intro i hi; interval_cases i
  · exact s1_S0
  · exact s1_S1
  · exact s1_S2
  · exact s1_S3
noncomputable def s1_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s1_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s1_cT.get (0,[]) i
noncomputable def s1_cutAt (i : Nat) : CutV := mkCutF true s1_zAt (s1_cAt i)
noncomputable def s1_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s1_kcAt (_ : Nat) : List Nat := []
def s1_permAt (_ : Nat) : List Nat := []
noncomputable def s1_t : FTabs := ⟨4, s1_cutAt, [(7,128),(13,8192),(19,524288),(30,0x40000000),(27,0x8000000),(29,0x20000000)], 0, s1_kwAt, 0, s1_kcAt, 0, s1_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_W : FTabsP true s1_R s1_T s1_t :=
  ⟨cutsGoodF s1_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s1_T (s1_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s1_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s1_T (s1_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s1_st5 (_ : Nat) : List Nat := []
theorem s1_I5 : LevelNF true s1_T 5 0 s1_st5 := by intro j hj; omega
noncomputable def s1_stT6 : BTree (Nat × Nat) := 
  TL [(0x7004003002001,0)]
noncomputable def s1_st6 (i : Nat) : List Nat := getW swAt (s1_stT6.get (0,0) i)
noncomputable def s1_hT6 : BTree (List Nat) := 
  TL [[0x4003002001]]
noncomputable def s1_h6 (i : Nat) : List Nat := s1_hT6.get [] i
noncomputable def s1_chk6 (j : Nat) : Bool := stOKF true s1_T s1_t 5 0 s1_st5 (s1_st6 j) (s1_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s1_C6 : sp s1_chk6 1 0 := span_ok (by decide +kernel)
theorem s1_I6 : LevelNF true s1_T 6 1 s1_st6 := levelStepF s1_B s1_W s1_I5 s1_C6
theorem s1_L : LowN true s1_R s1_T 7 := lowSearchF s1_B s1_I6 (by omega) (by decide +kernel)

def s25_T : Nat := 0xfee8fee8fee8fee8
def s25_R : List Nat := [0, 1, 2, 3]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
theorem s25_S0 : SliceN true s25_R s25_T (0x5555555555555555,4,[1, 2, 3]) := mkSlice (w:=0) s25_B s10_B s10_L (by decide +kernel)
theorem s25_S1 : SliceN true s25_R s25_T (0x3333333333333333,4,[0, 2, 3]) := mkSlice (w:=0) s25_B s10_B s10_L (by decide +kernel)
theorem s25_S2 : SliceN true s25_R s25_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s25_B s10_B s10_L (by decide +kernel)
theorem s25_S3 : SliceN true s25_R s25_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s25_B s10_B s10_L (by decide +kernel)
def s25_zAt : Nat → SliceD
  | 0 => (0x5555555555555555,4,[1,2,3])
  | 1 => (0x3333333333333333,4,[0,2,3])
  | 2 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
  | 3 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s25_Y : ∀ i < 4, SliceN true s25_R s25_T (s25_zAt i) := by
  intro i hi; interval_cases i
  · exact s25_S0
  · exact s25_S1
  · exact s25_S2
  · exact s25_S3
noncomputable def s25_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[]),(3,[])]
noncomputable def s25_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s25_cT.get (0,[]) i
noncomputable def s25_cutAt (i : Nat) : CutV := mkCutF true s25_zAt (s25_cAt i)
noncomputable def s25_kwT : BTree KwD := 
  TL [(3,4,2,5,1,6),(3,8,2,9,1,10)]
noncomputable def s25_kwAt (i : Nat) : KwD := s25_kwT.get (0,0,0,0,0,0) i
noncomputable def s25_kcAt (_ : Nat) : List Nat := []
def s25_permAt : Nat → List Nat
  | 0 => []
  | 1 => [1]
  | 2 => [2,1]
  | 3 => [1,2]
  | 4 => [1,2,1]
  | 5 => [1,0]
  | 6 => [0,1]
  | 7 => [0,2,1]
  | 8 => [1,2,0,1]
  | 9 => [0,1,2]
  | 10 => [0,1,2,1]
  | _ => []
noncomputable def s25_t : FTabs := ⟨4, s25_cutAt, [(3,8),(5,32),(9,512),(6,64),(12,4096),(10,1024),(7,128)], 2, s25_kwAt, 0, s25_kcAt, 11, s25_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_W : FTabsP true s25_R s25_T s25_t :=
  ⟨cutsGoodF s25_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s25_T (s25_kwAt j)) 2 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s25_kcAt j).all (fun e => Nat.blt e 2)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s25_T (s25_permAt j)) 11 0 = true) i (Nat.zero_le i) hi⟩
def s25_st2 (_ : Nat) : List Nat := []
theorem s25_I2 : LevelNF true s25_T 2 0 s25_st2 := by intro j hj; omega
noncomputable def s25_stT3 : BTree (Nat × Nat) := 
  TL [(0xe00d00c001,0)]
noncomputable def s25_st3 (i : Nat) : List Nat := getW swAt (s25_stT3.get (0,0) i)
noncomputable def s25_hT3 : BTree (List Nat) := 
  TL [[12290]]
noncomputable def s25_h3 (i : Nat) : List Nat := s25_hT3.get [] i
noncomputable def s25_chk3 (j : Nat) : Bool := stOKF true s25_T s25_t 2 0 s25_st2 (s25_st3 j) (s25_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C3 : sp s25_chk3 1 0 := span_ok (by decide +kernel)
theorem s25_I3 : LevelNF true s25_T 3 1 s25_st3 := levelStepF s25_B s25_W s25_I2 s25_C3
noncomputable def s25_stT4 : BTree (Nat × Nat) := 
  TL [(0xd00f003002001,0)]
noncomputable def s25_st4 (i : Nat) : List Nat := getW swAt (s25_stT4.get (0,0) i)
noncomputable def s25_hT4 : BTree (List Nat) := 
  TL [[8193,61452800]]
noncomputable def s25_h4 (i : Nat) : List Nat := s25_hT4.get [] i
noncomputable def s25_chk4 (j : Nat) : Bool := stOKF true s25_T s25_t 3 1 s25_st3 (s25_st4 j) (s25_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C4 : sp s25_chk4 1 0 := span_ok (by decide +kernel)
theorem s25_I4 : LevelNF true s25_T 4 1 s25_st4 := levelStepF s25_B s25_W s25_I3 s25_C4
noncomputable def s25_stT5 : BTree (Nat × Nat) := 
  TL [(0x4003010002001,0)]
noncomputable def s25_st5 (i : Nat) : List Nat := getW swAt (s25_stT5.get (0,0) i)
noncomputable def s25_hT5 : BTree (List Nat) := 
  TL [[0x4003002001,0xea7670c3a9d1c2,0xea6a7183a9a1c5,0xfa402003e8807]]
noncomputable def s25_h5 (i : Nat) : List Nat := s25_hT5.get [] i
noncomputable def s25_chk5 (j : Nat) : Bool := stOKF true s25_T s25_t 4 1 s25_st4 (s25_st5 j) (s25_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C5 : sp s25_chk5 1 0 := span_ok (by decide +kernel)
theorem s25_I5 : LevelNF true s25_T 5 1 s25_st5 := levelStepF s25_B s25_W s25_I4 s25_C5
noncomputable def s25_stT6 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s25_st6 (i : Nat) : List Nat := getW swAt (s25_stT6.get (0,0) i)
noncomputable def s25_hT6 : BTree (List Nat) := 
  TL [[0x4003002001,0xea645043a98940,0xea6e50c3a99942,0xea725143a9c144]]
noncomputable def s25_h6 (i : Nat) : List Nat := s25_hT6.get [] i
noncomputable def s25_chk6 (j : Nat) : Bool := stOKF true s25_T s25_t 5 1 s25_st5 (s25_st6 j) (s25_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s25_C6 : sp s25_chk6 1 0 := span_ok (by decide +kernel)
theorem s25_I6 : LevelNF true s25_T 6 1 s25_st6 := levelStepF s25_B s25_W s25_I5 s25_C6
theorem s25_L : LowN true s25_R s25_T 7 := lowSearchF s25_B s25_I6 (by omega) (by decide +kernel)

def s23_T : Nat := 0xfee8eee8fee8eee8
def s23_R : List Nat := [0, 1, 2, 3, 4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,12,28)]
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
theorem s23_S0 : SliceN true s23_R s23_T (0xffff0000ffff0000,7,[0, 1, 2, 3]) := mkSlice (w:=16) s23_B s25_B s25_L (by decide +kernel)
def s23_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff0000,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s23_Y : ∀ i < 1, SliceN true s23_R s23_T (s23_zAt i) := by
  intro i hi; interval_cases i
  · exact s23_S0
noncomputable def s23_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s23_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s23_cT.get (0,[]) i
noncomputable def s23_cutAt (i : Nat) : CutV := mkCutF true s23_zAt (s23_cAt i)
noncomputable def s23_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s23_kcAt (_ : Nat) : List Nat := []
def s23_permAt (_ : Nat) : List Nat := []
noncomputable def s23_t : FTabs := ⟨1, s23_cutAt, [(3,8),(5,32),(9,512),(28,0x10000000),(6,64),(10,1024),(19,524288),(21,2097152),(25,33554432)], 0, s23_kwAt, 0, s23_kcAt, 0, s23_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_W : FTabsP true s23_R s23_T s23_t :=
  ⟨cutsGoodF s23_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s23_T (s23_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s23_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s23_T (s23_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s23_st6 (_ : Nat) : List Nat := []
theorem s23_I6 : LevelNF true s23_T 6 0 s23_st6 := by intro j hj; omega
noncomputable def s23_stT7 : BTree (Nat × Nat) := 
  TL [(0x7004003002001,0)]
noncomputable def s23_st7 (i : Nat) : List Nat := getW swAt (s23_stT7.get (0,0) i)
noncomputable def s23_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s23_h7 (i : Nat) : List Nat := s23_hT7.get [] i
noncomputable def s23_chk7 (j : Nat) : Bool := stOKF true s23_T s23_t 6 0 s23_st6 (s23_st7 j) (s23_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s23_C7 : sp s23_chk7 1 0 := span_ok (by decide +kernel)
theorem s23_I7 : LevelNF true s23_T 7 1 s23_st7 := levelStepF s23_B s23_W s23_I6 s23_C7
theorem s23_L : LowN true s23_R s23_T 8 := lowSearchF s23_B s23_I7 (by omega) (by decide +kernel)

def s21_T : Nat := 0xeae8eae8eae8eae8
def s21_R : List Nat := [0, 1, 2, 3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
theorem s21_S0 : SliceN true s21_R s21_T (0xff00ff00ff00ff,4,[0, 1, 2]) := mkSlice (w:=0) s21_B s10_B s10_L (by decide +kernel)
def s21_zAt : Nat → SliceD
  | 0 => (0xff00ff00ff00ff,4,[0,1,2])
  | _ => (0,0,[])
theorem s21_Y : ∀ i < 1, SliceN true s21_R s21_T (s21_zAt i) := by
  intro i hi; interval_cases i
  · exact s21_S0
noncomputable def s21_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s21_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s21_cT.get (0,[]) i
noncomputable def s21_cutAt (i : Nat) : CutV := mkCutF true s21_zAt (s21_cAt i)
noncomputable def s21_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s21_kcAt (_ : Nat) : List Nat := []
def s21_permAt (_ : Nat) : List Nat := []
noncomputable def s21_t : FTabs := ⟨1, s21_cutAt, [(3,8),(5,32),(6,64),(9,512),(14,16384)], 0, s21_kwAt, 0, s21_kcAt, 0, s21_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_W : FTabsP true s21_R s21_T s21_t :=
  ⟨cutsGoodF s21_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s21_T (s21_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s21_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s21_T (s21_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s21_st3 (_ : Nat) : List Nat := []
theorem s21_I3 : LevelNF true s21_T 3 0 s21_st3 := by intro j hj; omega
noncomputable def s21_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s21_st4 (i : Nat) : List Nat := getW swAt (s21_stT4.get (0,0) i)
noncomputable def s21_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s21_h4 (i : Nat) : List Nat := s21_hT4.get [] i
noncomputable def s21_chk4 (j : Nat) : Bool := stOKF true s21_T s21_t 3 0 s21_st3 (s21_st4 j) (s21_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s21_C4 : sp s21_chk4 1 0 := span_ok (by decide +kernel)
theorem s21_I4 : LevelNF true s21_T 4 1 s21_st4 := levelStepF s21_B s21_W s21_I3 s21_C4
theorem s21_L : LowN true s21_R s21_T 5 := lowSearchF s21_B s21_I4 (by omega) (by decide +kernel)

def s20_T : Nat := 0xe8a8e888e8a8e888
def s20_R : List Nat := [0, 1, 2, 3, 4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
theorem s20_S0 : SliceN true s20_R s20_T (0xf0f0f0f0f0f0f0f0,5,[0, 1, 3, 4]) := mkSlice (w:=4) s20_B s21_B s21_L (by decide +kernel)
theorem s20_S1 : SliceN true s20_R s20_T (0xff000000ff00,4,[0, 1, 2]) := mkSlice (w:=8) s20_B s10_B s10_L (by decide +kernel)
theorem s20_S2 : SliceN true s20_R s20_T (0xffff0000ffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s20_B s9_B s9_L (by decide +kernel)
def s20_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4])
  | 1 => (0xff000000ff00,4,[0,1,2])
  | 2 => (0xffff0000ffff0000,5,[0,1,2,3])
  | _ => (0,0,[])
theorem s20_Y : ∀ i < 3, SliceN true s20_R s20_T (s20_zAt i) := by
  intro i hi; interval_cases i
  · exact s20_S0
  · exact s20_S1
  · exact s20_S2
noncomputable def s20_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[]),(1,[]),(2,[])]
noncomputable def s20_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s20_cT.get (0,[]) i
noncomputable def s20_cutAt (i : Nat) : CutV := mkCutF true s20_zAt (s20_cAt i)
noncomputable def s20_kwT : BTree KwD := 
  TL [(3,12,2,13,1,14),(21,10,20,11,17,14)]
noncomputable def s20_kwAt (i : Nat) : KwD := s20_kwT.get (0,0,0,0,0,0) i
noncomputable def s20_kcAt (_ : Nat) : List Nat := []
def s20_permAt : Nat → List Nat
  | 0 => []
  | _ => []
noncomputable def s20_t : FTabs := ⟨3, s20_cutAt, [(13,8192),(3,8),(14,16384),(21,2097152),(7,128),(11,2048),(19,524288),(30,0x40000000)], 2, s20_kwAt, 0, s20_kcAt, 1, s20_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s20_W : FTabsP true s20_R s20_T s20_t :=
  ⟨cutsGoodF s20_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s20_T (s20_kwAt j)) 2 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s20_kcAt j).all (fun e => Nat.blt e 2)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s20_T (s20_permAt j)) 1 0 = true) i (Nat.zero_le i) hi⟩
def s20_st3 (_ : Nat) : List Nat := []
theorem s20_I3 : LevelNF true s20_T 3 0 s20_st3 := by intro j hj; omega
noncomputable def s20_stT4 : BTree (Nat × Nat) := 
  TL [(0x7004011002001,0)]
noncomputable def s20_st4 (i : Nat) : List Nat := getW swAt (s20_stT4.get (0,0) i)
noncomputable def s20_hT4 : BTree (List Nat) := 
  TL [[]]
noncomputable def s20_h4 (i : Nat) : List Nat := s20_hT4.get [] i
noncomputable def s20_chk4 (j : Nat) : Bool := stOKF true s20_T s20_t 3 0 s20_st3 (s20_st4 j) (s20_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s20_C4 : sp s20_chk4 1 0 := span_ok (by decide +kernel)
theorem s20_I4 : LevelNF true s20_T 4 1 s20_st4 := levelStepF s20_B s20_W s20_I3 s20_C4
noncomputable def s20_stT5 : BTree (Nat × Nat) := 
  TL [(0x4003002001005,7),(0x4003010002001,7),(0x4003002001012,7),(0x400300200100b,7)]
noncomputable def s20_st5 (i : Nat) : List Nat := getW swAt (s20_stT5.get (0,0) i)
noncomputable def s20_hT5 : BTree (List Nat) := 
  TL [[50335746,0xfa300c03e8c02],[50335746,0xfa44283a98909],[12290],[8195]]
noncomputable def s20_h5 (i : Nat) : List Nat := s20_hT5.get [] i
noncomputable def s20_chk5 (j : Nat) : Bool := stOKF true s20_T s20_t 4 1 s20_st4 (s20_st5 j) (s20_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s20_C5 : sp s20_chk5 4 0 := span_ok (by decide +kernel)
theorem s20_I5 : LevelNF true s20_T 5 4 s20_st5 := levelStepF s20_B s20_W s20_I4 s20_C5
noncomputable def s20_stT6 : BTree (Nat × Nat) := 
  TL [(0x7004003002001,0)]
noncomputable def s20_st6 (i : Nat) : List Nat := getW swAt (s20_stT6.get (0,0) i)
noncomputable def s20_hT6 : BTree (List Nat) := 
  TL [[50335746,0xea645003a98840,0xea68d003a99a40]]
noncomputable def s20_h6 (i : Nat) : List Nat := s20_hT6.get [] i
noncomputable def s20_chk6 (j : Nat) : Bool := stOKF true s20_T s20_t 5 4 s20_st5 (s20_st6 j) (s20_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s20_C6 : sp s20_chk6 1 0 := span_ok (by decide +kernel)
theorem s20_I6 : LevelNF true s20_T 6 1 s20_st6 := levelStepF s20_B s20_W s20_I5 s20_C6
theorem s20_L : LowN true s20_R s20_T 7 := lowSearchF s20_B s20_I6 (by omega) (by decide +kernel)

def s27_T : Nat := 0xfee8eae8fee8eae8
def s27_R : List Nat := [0, 1, 2, 3, 4]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
theorem s27_S0 : SliceN true s27_R s27_T (0xffff0000ffff0000,7,[0, 1, 2, 3]) := mkSlice (w:=16) s27_B s25_B s25_L (by decide +kernel)
def s27_zAt : Nat → SliceD
  | 0 => (0xffff0000ffff0000,7,[0,1,2,3])
  | _ => (0,0,[])
theorem s27_Y : ∀ i < 1, SliceN true s27_R s27_T (s27_zAt i) := by
  intro i hi; interval_cases i
  · exact s27_S0
noncomputable def s27_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s27_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s27_cT.get (0,[]) i
noncomputable def s27_cutAt (i : Nat) : CutV := mkCutF true s27_zAt (s27_cAt i)
noncomputable def s27_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s27_kcAt (_ : Nat) : List Nat := []
def s27_permAt (_ : Nat) : List Nat := []
noncomputable def s27_t : FTabs := ⟨1, s27_cutAt, [(3,8),(5,32),(9,512),(26,67108864),(6,64),(19,524288),(28,0x10000000),(14,16384),(21,2097152),(25,33554432)], 0, s27_kwAt, 0, s27_kcAt, 0, s27_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_W : FTabsP true s27_R s27_T s27_t :=
  ⟨cutsGoodF s27_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s27_T (s27_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s27_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s27_T (s27_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s27_st6 (_ : Nat) : List Nat := []
theorem s27_I6 : LevelNF true s27_T 6 0 s27_st6 := by intro j hj; omega
noncomputable def s27_stT7 : BTree (Nat × Nat) := 
  TL [(0x7004003002001,0)]
noncomputable def s27_st7 (i : Nat) : List Nat := getW swAt (s27_stT7.get (0,0) i)
noncomputable def s27_hT7 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s27_h7 (i : Nat) : List Nat := s27_hT7.get [] i
noncomputable def s27_chk7 (j : Nat) : Bool := stOKF true s27_T s27_t 6 0 s27_st6 (s27_st7 j) (s27_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s27_C7 : sp s27_chk7 1 0 := span_ok (by decide +kernel)
theorem s27_I7 : LevelNF true s27_T 7 1 s27_st7 := levelStepF s27_B s27_W s27_I6 s27_C7
theorem s27_L : LowN true s27_R s27_T 8 := lowSearchF s27_B s27_I7 (by omega) (by decide +kernel)

def s5_T : Nat := 0xeac8eac8eac8eac8
def s5_R : List Nat := [0, 1, 2, 3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_zAt : Nat → SliceD
  | _ => (0,0,[])
theorem s5_Y : ∀ i < 0, SliceN true s5_R s5_T (s5_zAt i) := by omega
noncomputable def s5_cAt (_ : Nat) : Nat × List (Nat × Nat × Nat) := (0,[])
noncomputable def s5_cutAt (i : Nat) : CutV := mkCutF true s5_zAt (s5_cAt i)
noncomputable def s5_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s5_kcAt (_ : Nat) : List Nat := []
def s5_permAt (_ : Nat) : List Nat := []
noncomputable def s5_t : FTabs := ⟨0, s5_cutAt, [(3,8),(6,64),(9,512)], 0, s5_kwAt, 0, s5_kcAt, 0, s5_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s5_W : FTabsP true s5_R s5_T s5_t :=
  ⟨cutsGoodF s5_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s5_T (s5_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s5_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s5_T (s5_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s5_st2 (_ : Nat) : List Nat := []
theorem s5_I2 : LevelNF true s5_T 2 0 s5_st2 := by intro j hj; omega
noncomputable def s5_stT3 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s5_st3 (i : Nat) : List Nat := getW swAt (s5_stT3.get (0,0) i)
noncomputable def s5_hT3 : BTree (List Nat) := 
  TL [[]]
noncomputable def s5_h3 (i : Nat) : List Nat := s5_hT3.get [] i
noncomputable def s5_chk3 (j : Nat) : Bool := stOKF true s5_T s5_t 2 0 s5_st2 (s5_st3 j) (s5_h3 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s5_C3 : sp s5_chk3 1 0 := span_ok (by decide +kernel)
theorem s5_I3 : LevelNF true s5_T 3 1 s5_st3 := levelStepF s5_B s5_W s5_I2 s5_C3
theorem s5_L : LowN true s5_R s5_T 4 := lowSearchF s5_B s5_I3 (by omega) (by decide +kernel)

def s0_T : Nat := 0xfee8eae8eee88888
def s0_R : List Nat := [0, 1, 2, 3, 4, 5]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,17,25),(4,5,21),(5,5,37)]
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
theorem s0_S0 : SliceN true s0_R s0_T (0x3333333333333333,8,[0, 2, 3, 4, 5]) := mkSlice (w:=0) s0_B s17_B s17_L (by decide +kernel)
theorem s0_S1 : SliceN true s0_R s0_T (0x5555555555555555,7,[1, 2, 4, 3, 5]) := mkSlice (w:=0) s0_B s1_B s1_L (by decide +kernel)
theorem s0_S2 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f0,8,[0, 1, 4, 5, 3]) := mkSlice (w:=4) s0_B s23_B s23_L (by decide +kernel)
theorem s0_S3 : SliceN true s0_R s0_T (0x5050505050505050,5,[1, 4, 5, 3]) := mkSlice (w:=4) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S4 : SliceN true s0_R s0_T (0x5000500050005000,4,[1, 4, 5]) := mkSlice (w:=12) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S5 : SliceN true s0_R s0_T (0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 4, 5]) := mkSlice (w:=0) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S6 : SliceN true s0_R s0_T (0x3030303030303030,5,[0, 4, 5, 3]) := mkSlice (w:=4) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S7 : SliceN true s0_R s0_T (0xf0000000f0,4,[0, 1, 5]) := mkSlice (w:=4) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S8 : SliceN true s0_R s0_T (0x5555000055550000,5,[1, 2, 3, 5]) := mkSlice (w:=16) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S9 : SliceN true s0_R s0_T (0xf0f0f0f,5,[0, 1, 3, 4]) := mkSlice (w:=0) s0_B s12_B s12_L (by decide +kernel)
theorem s0_S10 : SliceN true s0_R s0_T (0x5555555500000000,5,[1, 2, 3, 4]) := mkSlice (w:=32) s0_B s12_B s12_L (by decide +kernel)
theorem s0_S11 : SliceN true s0_R s0_T (0xff00ff00ff00ff00,8,[0, 1, 4, 5, 2]) := mkSlice (w:=8) s0_B s27_B s27_L (by decide +kernel)
theorem s0_S12 : SliceN true s0_R s0_T (0xffff0000ffff,7,[0, 1, 5, 2, 3]) := mkSlice (w:=0) s0_B s20_B s20_L (by decide +kernel)
theorem s0_S13 : SliceN true s0_R s0_T (0x5500550000000000,4,[1, 2, 4]) := mkSlice (w:=40) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S14 : SliceN true s0_R s0_T (0x3300330033003300,5,[0, 4, 5, 2]) := mkSlice (w:=8) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S15 : SliceN true s0_R s0_T (0x4444444444444444,4,[2, 4, 3, 5]) := mkSlice (w:=2) s0_B s5_B s5_L (by decide +kernel)
theorem s0_S16 : SliceN true s0_R s0_T (0xffff0000ffff0000,8,[0, 1, 2, 3, 5]) := mkSlice (w:=16) s0_B s23_B s23_L (by decide +kernel)
theorem s0_S17 : SliceN true s0_R s0_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s0_B s27_B s27_L (by decide +kernel)
theorem s0_S18 : SliceN true s0_R s0_T (0xf000f000f000f000,7,[0, 1, 4, 5]) := mkSlice (w:=12) s0_B s25_B s25_L (by decide +kernel)
theorem s0_S19 : SliceN true s0_R s0_T (0xffff00000000,5,[0, 1, 2, 3]) := mkSlice (w:=32) s0_B s21_B s21_L (by decide +kernel)
theorem s0_S20 : SliceN true s0_R s0_T (0x5555000000000000,4,[1, 2, 3]) := mkSlice (w:=48) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S21 : SliceN true s0_R s0_T (0x3333000000000000,4,[0, 2, 3]) := mkSlice (w:=48) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S22 : SliceN true s0_R s0_T (0xff000000ff00,5,[0, 1, 5, 2]) := mkSlice (w:=8) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S23 : SliceN true s0_R s0_T (0xf0f0000,4,[0, 1, 3]) := mkSlice (w:=16) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S24 : SliceN true s0_R s0_T (0xf0f0f0f00000000,5,[0, 1, 3, 4]) := mkSlice (w:=32) s0_B s9_B s9_L (by decide +kernel)
theorem s0_S25 : SliceN true s0_R s0_T (16711680,4,[0, 1, 2]) := mkSlice (w:=16) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S26 : SliceN true s0_R s0_T (0xffff000000000000,7,[0, 1, 2, 3]) := mkSlice (w:=48) s0_B s25_B s25_L (by decide +kernel)
theorem s0_S27 : SliceN true s0_R s0_T (0xf000f00,4,[0, 1, 4]) := mkSlice (w:=8) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S28 : SliceN true s0_R s0_T (0x3000300030003000,4,[0, 4, 5]) := mkSlice (w:=12) s0_B s10_B s10_L (by decide +kernel)
theorem s0_S29 : SliceN true s0_R s0_T (0xff00000000,4,[0, 1, 2]) := mkSlice (w:=32) s0_B s10_B s10_L (by decide +kernel)
def s0_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,8,[0,2,3,4,5])
  | 1 => (0x5555555555555555,7,[1,2,4,3,5])
  | 2 => (0xf0f0f0f0f0f0f0f0,8,[0,1,4,5,3])
  | 3 => (0x5050505050505050,5,[1,4,5,3])
  | 4 => (0x5000500050005000,4,[1,4,5])
  | 5 => (0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5])
  | 6 => (0x3030303030303030,5,[0,4,5,3])
  | 7 => (0xf0000000f0,4,[0,1,5])
  | 8 => (0x5555000055550000,5,[1,2,3,5])
  | 9 => (0xf0f0f0f,5,[0,1,3,4])
  | 10 => (0x5555555500000000,5,[1,2,3,4])
  | 11 => (0xff00ff00ff00ff00,8,[0,1,4,5,2])
  | 12 => (0xffff0000ffff,7,[0,1,5,2,3])
  | 13 => (0x5500550000000000,4,[1,2,4])
  | 14 => (0x3300330033003300,5,[0,4,5,2])
  | 15 => (0x4444444444444444,4,[2,4,3,5])
  | 16 => (0xffff0000ffff0000,8,[0,1,2,3,5])
  | 17 => (0xffffffff00000000,8,[0,1,2,3,4])
  | 18 => (0xf000f000f000f000,7,[0,1,4,5])
  | 19 => (0xffff00000000,5,[0,1,2,3])
  | 20 => (0x5555000000000000,4,[1,2,3])
  | 21 => (0x3333000000000000,4,[0,2,3])
  | 22 => (0xff000000ff00,5,[0,1,5,2])
  | 23 => (0xf0f0000,4,[0,1,3])
  | 24 => (0xf0f0f0f00000000,5,[0,1,3,4])
  | 25 => (16711680,4,[0,1,2])
  | 26 => (0xffff000000000000,7,[0,1,2,3])
  | 27 => (0xf000f00,4,[0,1,4])
  | 28 => (0x3000300030003000,4,[0,4,5])
  | 29 => (0xff00000000,4,[0,1,2])
  | _ => (0,0,[])
theorem s0_Y : ∀ i < 30, SliceN true s0_R s0_T (s0_zAt i) := by
  intro i hi; interval_cases i
  · exact s0_S0
  · exact s0_S1
  · exact s0_S2
  · exact s0_S3
  · exact s0_S4
  · exact s0_S5
  · exact s0_S6
  · exact s0_S7
  · exact s0_S8
  · exact s0_S9
  · exact s0_S10
  · exact s0_S11
  · exact s0_S12
  · exact s0_S13
  · exact s0_S14
  · exact s0_S15
  · exact s0_S16
  · exact s0_S17
  · exact s0_S18
  · exact s0_S19
  · exact s0_S20
  · exact s0_S21
  · exact s0_S22
  · exact s0_S23
  · exact s0_S24
  · exact s0_S25
  · exact s0_S26
  · exact s0_S27
  · exact s0_S28
  · exact s0_S29
noncomputable def s0_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[(1,0,1)]),(3,[]),(4,[]),(5,[(1,0,1)]),(6,[]),(7,[])]) (
  TL [(17,[(1,0,2),(2,5,1)]),(26,[(1,0,2),(2,4,1)]),(26,[(1,0,2)]),(2,[(1,0,3)]),(17,[(1,1,2),(2,5,0)]),(26,[(1,1,2),(2,4,0)]),(26,[(1,1,2)]),(0,[(0,2,4)])])) (
  TL [(16,[(1,0,1),(2,5,2)]),(26,[(1,0,1)]),(0,[(0,1,4),(1,5,0)]),(2,[(1,0,3),(1,0,1)]),(17,[(1,0,1),(1,0,2)]),(26,[(1,0,1),(1,0,2)]),(17,[(1,0,1),(1,1,2)]),(26,[(1,0,1),(1,1,2)])])) (TN (
  TL [(16,[(1,0,1)]),(17,[(1,0,1)]),(18,[(1,0,1)]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[])]) (
  TL [(0,[(0,0,1)]),(0,[(3,0,1)]),(27,[]),(0,[(3,0,2)]),(16,[]),(17,[]),(28,[]),(29,[])]))) (TN (TN (TN (
  TL [(8,[]),(9,[]),(10,[]),(11,[(1,0,1)]),(12,[(1,0,1)]),(13,[]),(14,[]),(15,[])]) (
  TL [(18,[(1,0,3),(2,4,1)]),(26,[(1,0,3),(2,4,1)]),(18,[(1,0,3)]),(26,[(1,0,3)]),(18,[(1,1,3)]),(26,[(1,1,3)])])) (
  TL [(0,[(0,1,4)]),(0,[(0,2,3),(3,5,0)]),(16,[(1,0,1),(2,5,3)]),(26,[(1,0,1),(2,4,3)]),(5,[(2,0,1)]),(5,[(0,0,1)]),(11,[]),(18,[])])) (TN (
  TL [(24,[]),(5,[]),(25,[]),(12,[]),(0,[(0,1,3),(1,5,0)]),(2,[(1,0,2),(1,0,1)]),(16,[(1,0,2),(1,0,1)]),(2,[(1,0,1),(2,5,2)])]) (
  TL [(0,[(0,2,3)]),(0,[(0,2,3),(1,5,0)]),(0,[(0,1,3)]),(26,[]),(5,[(3,0,1)]),(2,[(1,0,1),(1,5,3)]),(0,[(0,3,2),(1,0,5),(0,6,1)]),(2,[(1,0,3),(2,5,1)])])))
noncomputable def s0_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s0_cT.get (0,[]) i
noncomputable def s0_cutAt (i : Nat) : CutV := mkCutF true s0_zAt (s0_cAt i)
noncomputable def s0_kwT : BTree KwD := TN (TN (
  TL [(21,42,17,46,5,58),(60,17,56,21,52,25),(41,6,40,7,9,38),(60,6,52,7,28,38),(3,20,2,21,1,22),(22,17,20,19,18,21),(21,18,17,22,20,19),(60,9,44,25,28,41)]) (
  TL [(22,5,6,21,20,7),(21,18,20,19,17,22),(21,6,5,22,20,7)])) (
  TL [(22,44,20,45,6,60),(60,6,28,7,44,22),(3,36,2,37,1,38),(38,17,36,19,34,21),(37,18,33,22,36,19),(21,34,20,35,17,38),(21,10,5,26,20,11),(26,17,24,19,18,25)])
noncomputable def s0_kwAt (i : Nat) : KwD := s0_kwT.get (0,0,0,0,0,0) i
noncomputable def s0_kcT : BTree (List Nat) := 
  TL [[4,5,6],[10,11,12],[13,0,14],[5,0,16],[17,0,18]]
noncomputable def s0_kcAt (i : Nat) : List Nat := s0_kcT.get [] i
def s0_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3,4,2,3]
  | _ => []
noncomputable def s0_t : FTabs := ⟨78, s0_cutAt, [(3,8),(21,2097152),(25,33554432),(37,0x2000000000),(22,4194304),(26,67108864),(41,0x20000000000),(60,0x1000000000000000),(38,0x4000000000),(11,2048),(7,128),(19,524288),(35,0x800000000),(46,0x400000000000),(58,0x400000000000000),(53,0x20000000000000),(29,0x20000000),(57,0x200000000000000),(54,0x40000000000000),(30,0x40000000),(45,0x200000000000),(15,32768),(43,0x80000000000)], 19, s0_kwAt, 5, s0_kcAt, 2, s0_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_W : FTabsP true s0_R s0_T s0_t :=
  ⟨cutsGoodF s0_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s0_T (s0_kwAt j)) 19 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s0_kcAt j).all (fun e => Nat.blt e 19)) 5 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s0_T (s0_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s0_st5 (_ : Nat) : List Nat := []
theorem s0_I5 : LevelNF true s0_T 5 0 s0_st5 := by intro j hj; omega
noncomputable def s0_stT6 : BTree (Nat × Nat) := 
  TL [(0x14004013002001,86023)]
noncomputable def s0_st6 (i : Nat) : List Nat := getW swAt (s0_stT6.get (0,0) i)
noncomputable def s0_hT6 : BTree (List Nat) := 
  TL [[0x1801003f]]
noncomputable def s0_h6 (i : Nat) : List Nat := s0_hT6.get [] i
noncomputable def s0_chk6 (j : Nat) : Bool := stOKF true s0_T s0_t 5 0 s0_st5 (s0_st6 j) (s0_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C6 : sp s0_chk6 1 0 := span_ok (by decide +kernel)
theorem s0_I6 : LevelNF true s0_T 6 1 s0_st6 := levelStepF s0_B s0_W s0_I5 s0_C6
noncomputable def s0_stT7 : BTree (Nat × Nat) := TN (TN (
  TL [(0x3010002001016,28676),(0x3010017002001,0x15007018),(0x4019003010002,86023),(0x401a003010001,86023),(0x400300200101b,86023),(0x1c003010002001,0x15007004),(0x401c003010002,86023),(0x401d003010001,86023)]) (
  TL [(0x4003002001023,86023),(0x4003002001024,86023),(0x4003002001025,86023)])) (
  TL [(0x400300200101e,86023),(0x4019003002012,86023),(0x401f003002001,86023),(0x401c003002012,86023),(0x18003020002001,86023),(0x14003002001021,86023),(0x2201c003002001,0x15007004),(0x1c003002001023,0x15007004)])
noncomputable def s0_st7 (i : Nat) : List Nat := getW swAt (s0_stT7.get (0,0) i)
noncomputable def s0_hT7 : BTree (List Nat) := TN (TN (
  TL [[0x101401601500a008,53271],[0x1b008009005010,4104708],[0x101e01d004006001,126989,4099010],[0xd007006002010],[0x1005008006001002,0x102000b00a009003,135181],[0x100a010006001004,12299],[0x1024006023001004,0x2602500e00a,0xfb402803ecbc2],[0x100a007006002010,163879]]) (
  TL [[0x1001008002006010,0x1041023007009005,66],[0x1005008006010001,0x46045004009],[0x100600100200800e,0x4a04900a009003]])) (
  TL [[0x1003006005001002,0x102a00b00a009008,0x2c02b00d],[0x100802e006004],[0x100600500b001004,0x15009008023010],[0x100a02e00600b004,0x15005023001],[0x1500e009005008],[0xe00103a005008,4109251],[0x100601002303d004,0x101500501b03e001,11,61444375],[0x101000a001006004,262179,4114951]])
noncomputable def s0_h7 (i : Nat) : List Nat := s0_hT7.get [] i
noncomputable def s0_chk7 (j : Nat) : Bool := stOKF true s0_T s0_t 6 1 s0_st6 (s0_st7 j) (s0_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C7_0 : sp s0_chk7 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C7_1 : sp s0_chk7 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C7_2 : sp s0_chk7 3 16 := span_ok (by decide +kernel)
theorem s0_C7 : sp s0_chk7 19 0 := (range_split s0_C7_0 (range_split s0_C7_1 s0_C7_2))
theorem s0_I7 : LevelNF true s0_T 7 19 s0_st7 := levelStepF s0_B s0_W s0_I6 s0_C7
noncomputable def s0_stT8 : BTree (Nat × Nat) := TN (TN (TN (
  TL [(0x3010002001026,0x15007004),(0x3010002001027,0x15007004),(0x3010011002001,0x15007004),(0x3010002001028,0x15007004),(0x3010017002001,0x15007004),(0x4003017002001,86023),(0x3010002001029,0x15007004),(0x4003002001029,86023)]) (
  TL [(0x400300203e001,86023),(0x400300200103f,86023),(0x4003002040001,86023),(0x18003002001021,86023),(0x4019003002001,86023),(0x401a003002001,86023),(0x401c003002001,86023),(0x401d003002001,86023)])) (
  TL [(0x4003002001030,86023),(0x3002001032031,0x15007004),(0x4003033002001,86023),(0x4003002001034,86023),(0x3002001035026,0x15007004),(0x3002001035031,0x15007004),(0x4003020002001,86023),(0x7004002001036,21)])) (TN (TN (
  TL [(0x302a010002001,0x15007004),(0x302b010002001,0x15007004),(0x2c003010002001,0x15007004),(0x400302d002001,86023),(0x302a002001012,0x15007004),(0x302b002001012,0x15007004),(0x400302e002001,86023),(0x400300200102f,7)]) (
  TL [(0x41004003002001,86023),(0x42004003002001,86023)])) (
  TL [(0x4003002001037,86023),(0x18003002001038,86023),(0x4003039002001,86023),(0x400300200103a,86023),(0x400300200103b,86023),(0x3002001027021,86023),(0x400300203c001,86023),(0x400300203d001,86023)]))
noncomputable def s0_st8 (i : Nat) : List Nat := getW swAt (s0_stT8.get (0,0) i)
noncomputable def s0_hT8 : BTree (List Nat) := TN (TN (TN (
  TL [[0x1005006004002003,0x100a009008007001,11],[0x100900c001002005,0x101000d00800f00e,4,4098067],[0x1002007004003006,0x100900c005013001,0x1900a01800b00d,0xfa4f443a9940f,4102164],[0x1013003004007006,0x100b00d009005010,0x1900a018,0xfa605003e8bc6],[0x100200f01000500c,0x100601b008013001,0xe00900d003,0xfa204403e8b84,0xfa20683a998d9],[0x100100f00c005008,0xa00b01b00200e],[0x101300c00f010005,0x100d00300601b008,0xe00b009,4099014],[0x100b00e00f005008,0x1000c00a]]) (
  TL [[0x100e01b00f005008,0x100b00a009003006,55],[0x1000200e00a008,20488640],[0x100101600a00e008,83959859],[0x100901b00f001008,0x1603901800c,61495688],[0x1009005006008004,0x1d00a014,0xea6a70003e8800,0xfa201c3aa1ac0,0x4e2ae1c1388987],[0x1014006008010007,0x101600203b01700a,0xb001005,0x4e226083a9b980,20489090],[0x100b00a005006004,0x100e01501b023043,68,0xea7a7003a9d940,0xea9a51c3aa3ac0,0xea9ed1c1389187,0xea98e283aa8b87],[0x101600a006010007,0x100202903304701b,4101,0x4e246083a9f980,61512578]])) (
  TL [[0xe001008002005],[0x1005006008010004,0x100101800b002007,0xa019016003],[0x100a010007005004,0x1800b009008003],[0x100b017009005008,86026],[0x1005009002004008,0x7015016018006],[0x1006018016004008,0x1003001002007010,10,4128769],[0x100f009005002008,0x101b00401300b010,12,61491410],[0x1005004006008002,0xb00a009]])) (TN (TN (
  TL [[0x1010007004003006,0x100100201100d005,0xb01301400a008,0xea6a80803e8802,0x4e228343a9ba08,0xea72c3403ec28d,70613],[0x1007012004003006,0x1002013005008010,0xb00a015029001,0xea7a8083a9d982,0x4e248343a9fa08,0xea84c3403e928d,0x127503a9a091,0x44e6c0006bd4],[0x100a00f00800500e,0x100202200b01300c,0x3006015010001,0xfa203c03e880e,0x1a05c03e8811,18455],[0xe001008002005],[0x102d002009005004,0x100700a014003015,65537,0xea868201389a02],[0x100201500500b004,0x101000100700302d,41,0xea8e8203aa2a02],[0x100700a00b003002,0x8013010005009,4102157],[0x100900500a002008,16395]]) (
  TL [[0x100b00a00e008005,0x4c00904b015001,61516680],[0x104e04d00a00e008,0x900f010]])) (
  TL [[0x100a001008002005,11],[0x1030015009005008,17,61491649],[0x100f01000e008005,0xb00a009],[0xa00e005008],[0x103300a00b005008,33660931],[0x100e010001005008,0xf00700c],[0x100a005006007004,0x100b009008019018,55,4129604],[0x101101700f016008,0x1400a00b001]]))
noncomputable def s0_h8 (i : Nat) : List Nat := s0_hT8.get [] i
noncomputable def s0_chk8 (j : Nat) : Bool := stOKF true s0_T s0_t 7 19 s0_st7 (s0_st8 j) (s0_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_0 : sp s0_chk8 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_1 : sp s0_chk8 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_2 : sp s0_chk8 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_3 : sp s0_chk8 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_4 : sp s0_chk8 8 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C8_5 : sp s0_chk8 2 40 := span_ok (by decide +kernel)
theorem s0_C8 : sp s0_chk8 42 0 := (range_split s0_C8_0 (range_split s0_C8_1 (range_split s0_C8_2 (range_split s0_C8_3 (range_split s0_C8_4 s0_C8_5)))))
theorem s0_I8 : LevelNF true s0_T 8 42 s0_st8 := levelStepF s0_B s0_W s0_I7 s0_C8
noncomputable def s0_stT9 : BTree (Nat × Nat) := TN (
  TL [(0x4003010002001,86023),(0x4003002001012,86023),(0x4003002001043,86023),(0x4003002001026,86023),(0x4003002001038,86023),(0x4003002001027,86023),(0x4003002001031,86023),(0x4003002001021,86023)]) (
  TL [(0x400302a002001,86023),(0x400302b002001,86023),(0x402c003002001,86023)])
noncomputable def s0_st9 (i : Nat) : List Nat := getW swAt (s0_stT9.get (0,0) i)
noncomputable def s0_hT9 : BTree (List Nat) := TN (
  TL [[0x101100c003002001,0x2201301c01a012,0xea66d0c3a98b42,0xea68d143a99344,0xea6ed2c3a9a84b,0xea763303a9c84c,0xea7ef303a9eb4c,0xea70d343a9b04d,0xea783383a9d04e,0xea80f383a9f34e,0xea861443aa0850,0xea8a14c3aa2052],[0x1009004005001002,0x101c01100c01a003,0x1500e00b012,0xea90f143aa3bc3,0xea961443aa4850,61497426],[0x100a006030003002,0x101a00100500900b,0x1201c01102f00c,0xeaa100c3aa69c1,0x620343aa93c5,61514573],[0x103001a003002006,0x103201901800a005,0x1c01100c004001,0x247143aaa9c1,0xea625183aac3c5,0xeab8d343aacb49],[0x102f030005008002,0x100300100b01b009,0x400c01201c011,0xeabf0083aae9c1,0xeac63483ab13c5],[0x100e01b002008005,0x101a00102f03000c,0x3401201101c003,0xea7eb043ab29c1,0xead4f143ab38c5,0xead6e303a99946],[0x103001a003001006,0x100700201901800a,0x1301201c01100c,0xeae0f143ab69c0,0xeab6d243aa9849],[0x103001b00c001008,0x100301a00200f02f,0x3801201101c,0xea7eb003ab89c0,0xeaecf143ab98c5,0xeaee3483ab5b88]]) (
  TL [[0x101100301a008006,0x103b01400a030013,0x3c01200c001002,0xea929003aa0940,0xeaf66183abc981,57490],[0x100a01200301a006,0x102903603c01b030,0xc018001002013,0xea969003aa1940,0xeac82143abe981,0xeaf0e283abf986,0x38f3400089cd],[0x101800c00a00e008,0x100204803c012030,0x1c02f00301a001,0xeb026083aa2940,0xeb0661c3ab3b82,0x220403ab9b87,110612]])
noncomputable def s0_h9 (i : Nat) : List Nat := s0_hT9.get [] i
noncomputable def s0_chk9 (j : Nat) : Bool := stOKF true s0_T s0_t 8 42 s0_st8 (s0_st9 j) (s0_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_0 : sp s0_chk9 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C9_1 : sp s0_chk9 3 8 := span_ok (by decide +kernel)
theorem s0_C9 : sp s0_chk9 11 0 := (range_split s0_C9_0 s0_C9_1)
theorem s0_I9 : LevelNF true s0_T 9 11 s0_st9 := levelStepF s0_B s0_W s0_I8 s0_C9
noncomputable def s0_stT10 : BTree (Nat × Nat) := 
  TL [(0x7004003002001,21)]
noncomputable def s0_st10 (i : Nat) : List Nat := getW swAt (s0_stT10.get (0,0) i)
noncomputable def s0_hT10 : BTree (List Nat) := 
  TL [[0x103603502f030001,60,0xea669003a98940,0xea6ed043a9a841,0xea76d083a9c842,0xea70d0c3a9b043,0xea78d103a9d044,0xea7ed183a9eb45,0xea80d203a9f347,0xea8612c3aa084a,0xea8a1343aa204c]]
noncomputable def s0_h10 (i : Nat) : List Nat := s0_hT10.get [] i
noncomputable def s0_chk10 (j : Nat) : Bool := stOKF true s0_T s0_t 9 11 s0_st9 (s0_st10 j) (s0_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s0_C10 : sp s0_chk10 1 0 := span_ok (by decide +kernel)
theorem s0_I10 : LevelNF true s0_T 10 1 s0_st10 := levelStepF s0_B s0_W s0_I9 s0_C10
theorem s0_L : LowN true s0_R s0_T 11 := lowSearchF s0_B s0_I10 (by omega) (by decide +kernel)

def s46_T : Nat := 0xe8a8a800e8a8a800
def s46_R : List Nat := [0, 1, 2, 3, 4]
def s46_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,9,13),(3,3,11),(4,3,19)]
theorem s46_B : baseOK s46_T s46_R s46_E = true := by decide +kernel
theorem s46_L : LowN false s46_R s46_T 8 := lower_down s17_L

def s52_T : Nat := 0xfee8eee8fee8eee8
def s52_R : List Nat := [0, 1, 2, 3, 4]
def s52_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,12,28)]
theorem s52_B : baseOK s52_T s52_R s52_E = true := by decide +kernel
theorem s52_L : LowN false s52_R s52_T 8 := lower_down s23_L

def s30_T : Nat := 0xe888a080e888a080
def s30_R : List Nat := [0, 1, 2, 3, 4]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
theorem s30_L : LowN false s30_R s30_T 7 := lower_down s1_L

def s38_T : Nat := 0xe8a8e8a8e8a8e8a8
def s38_R : List Nat := [0, 1, 2, 3]
def s38_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem s38_B : baseOK s38_T s38_R s38_E = true := by decide +kernel
theorem s38_L : LowN false s38_R s38_T 5 := lower_down s9_L

def s39_T : Nat := 0xe8e8e8e8e8e8e8e8
def s39_R : List Nat := [0, 1, 2]
def s39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem s39_B : baseOK s39_T s39_R s39_E = true := by decide +kernel
theorem s39_L : LowN false s39_R s39_T 4 := lower_down s10_L

def s24_T : Nat := 0xeee8eee8eee8eee8
def s24_R : List Nat := [0, 1, 2, 3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
theorem s24_S0 : SliceN true s24_R s24_T (0xf0f0f0f0f0f0f0f,4,[0, 1, 3]) := mkSlice (w:=0) s24_B s10_B s10_L (by decide +kernel)
def s24_zAt : Nat → SliceD
  | 0 => (0xf0f0f0f0f0f0f0f,4,[0,1,3])
  | _ => (0,0,[])
theorem s24_Y : ∀ i < 1, SliceN true s24_R s24_T (s24_zAt i) := by
  intro i hi; interval_cases i
  · exact s24_S0
noncomputable def s24_cT : BTree (Nat × List (Nat × Nat × Nat)) := 
  TL [(0,[])]
noncomputable def s24_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s24_cT.get (0,[]) i
noncomputable def s24_cutAt (i : Nat) : CutV := mkCutF true s24_zAt (s24_cAt i)
noncomputable def s24_kwAt (_ : Nat) : KwD := (0,0,0,0,0,0)
noncomputable def s24_kcAt (_ : Nat) : List Nat := []
def s24_permAt (_ : Nat) : List Nat := []
noncomputable def s24_t : FTabs := ⟨1, s24_cutAt, [(3,8),(5,32),(9,512),(6,64),(10,1024)], 0, s24_kwAt, 0, s24_kcAt, 0, s24_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_W : FTabsP true s24_R s24_T s24_t :=
  ⟨cutsGoodF s24_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s24_T (s24_kwAt j)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s24_kcAt j).all (fun e => Nat.blt e 0)) 0 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s24_T (s24_permAt j)) 0 0 = true) i (Nat.zero_le i) hi⟩
def s24_st3 (_ : Nat) : List Nat := []
theorem s24_I3 : LevelNF true s24_T 3 0 s24_st3 := by intro j hj; omega
noncomputable def s24_stT4 : BTree (Nat × Nat) := 
  TL [(0x4003002001,0)]
noncomputable def s24_st4 (i : Nat) : List Nat := getW swAt (s24_stT4.get (0,0) i)
noncomputable def s24_hT4 : BTree (List Nat) := 
  TL [[1]]
noncomputable def s24_h4 (i : Nat) : List Nat := s24_hT4.get [] i
noncomputable def s24_chk4 (j : Nat) : Bool := stOKF true s24_T s24_t 3 0 s24_st3 (s24_st4 j) (s24_h4 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s24_C4 : sp s24_chk4 1 0 := span_ok (by decide +kernel)
theorem s24_I4 : LevelNF true s24_T 4 1 s24_st4 := levelStepF s24_B s24_W s24_I3 s24_C4
theorem s24_L : LowN true s24_R s24_T 5 := lowSearchF s24_B s24_I4 (by omega) (by decide +kernel)

def s53_T : Nat := 0xeee8eee8eee8eee8
def s53_R : List Nat := [0, 1, 2, 3]
def s53_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s53_B : baseOK s53_T s53_R s53_E = true := by decide +kernel
theorem s53_L : LowN false s53_R s53_T 5 := lower_down s24_L

def s54_T : Nat := 0xfee8fee8fee8fee8
def s54_R : List Nat := [0, 1, 2, 3]
def s54_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s54_B : baseOK s54_T s54_R s54_E = true := by decide +kernel
theorem s54_L : LowN false s54_R s54_T 7 := lower_down s25_L

def s56_T : Nat := 0xfee8eae8fee8eae8
def s56_R : List Nat := [0, 1, 2, 3, 4]
def s56_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,10,26)]
theorem s56_B : baseOK s56_T s56_R s56_E = true := by decide +kernel
theorem s56_L : LowN false s56_R s56_T 8 := lower_down s27_L

def s50_T : Nat := 0xeae8eae8eae8eae8
def s50_R : List Nat := [0, 1, 2, 3]
def s50_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem s50_B : baseOK s50_T s50_R s50_E = true := by decide +kernel
theorem s50_L : LowN false s50_R s50_T 5 := lower_down s21_L

def s41_T : Nat := 0xe888e888e888e888
def s41_R : List Nat := [0, 1, 2, 3]
def s41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem s41_B : baseOK s41_T s41_R s41_E = true := by decide +kernel
theorem s41_L : LowN false s41_R s41_T 5 := lower_down s12_L

def s34_T : Nat := 0xeac8eac8eac8eac8
def s34_R : List Nat := [0, 1, 2, 3]
def s34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
theorem s34_L : LowN false s34_R s34_T 4 := lower_down s5_L

def s49_T : Nat := 0xe8a8e888e8a8e888
def s49_R : List Nat := [0, 1, 2, 3, 4]
def s49_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,9,13),(3,5,13),(4,5,21)]
theorem s49_B : baseOK s49_T s49_R s49_E = true := by decide +kernel
theorem s49_L : LowN false s49_R s49_T 7 := lower_down s20_L

def s29_T : Nat := 0xfee8eae8eee88888
def s29_R : List Nat := [0, 1, 2, 3, 4, 5]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,17,25),(4,5,21),(5,5,37)]
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
theorem s29_S0 : SliceN false s29_R s29_T (0x3333333333333333,8,[0, 2, 3, 4, 5]) := mkSlice (w:=0) s29_B s46_B s46_L (by decide +kernel)
theorem s29_S1 : SliceN false s29_R s29_T (0xf0f0f0f0f0f0f0f0,8,[0, 1, 4, 5, 3]) := mkSlice (w:=4) s29_B s52_B s52_L (by decide +kernel)
theorem s29_S2 : SliceN false s29_R s29_T (0x5555555555555555,7,[1, 2, 4, 3, 5]) := mkSlice (w:=0) s29_B s30_B s30_L (by decide +kernel)
theorem s29_S3 : SliceN false s29_R s29_T (0x3030303030303030,5,[0, 4, 5, 3]) := mkSlice (w:=4) s29_B s38_B s38_L (by decide +kernel)
theorem s29_S4 : SliceN false s29_R s29_T (0x5000500050005000,4,[1, 4, 5]) := mkSlice (w:=12) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S5 : SliceN false s29_R s29_T (0xffff0000ffff0000,8,[0, 1, 2, 3, 5]) := mkSlice (w:=16) s29_B s52_B s52_L (by decide +kernel)
theorem s29_S6 : SliceN false s29_R s29_T (0xffff0000,5,[0, 1, 2, 3]) := mkSlice (w:=16) s29_B s53_B s53_L (by decide +kernel)
theorem s29_S7 : SliceN false s29_R s29_T (0x3300330033003300,5,[0, 4, 5, 2]) := mkSlice (w:=8) s29_B s38_B s38_L (by decide +kernel)
theorem s29_S8 : SliceN false s29_R s29_T (0xffff000000000000,7,[0, 1, 2, 3]) := mkSlice (w:=48) s29_B s54_B s54_L (by decide +kernel)
theorem s29_S9 : SliceN false s29_R s29_T (0xff00ff00ff00ff00,8,[0, 1, 4, 5, 2]) := mkSlice (w:=8) s29_B s56_B s56_L (by decide +kernel)
theorem s29_S10 : SliceN false s29_R s29_T (0xffff00000000,5,[0, 1, 2, 3]) := mkSlice (w:=32) s29_B s50_B s50_L (by decide +kernel)
theorem s29_S11 : SliceN false s29_R s29_T (0xffffffff00000000,8,[0, 1, 2, 3, 4]) := mkSlice (w:=32) s29_B s56_B s56_L (by decide +kernel)
theorem s29_S12 : SliceN false s29_R s29_T (0x5555000055550000,5,[1, 2, 3, 5]) := mkSlice (w:=16) s29_B s38_B s38_L (by decide +kernel)
theorem s29_S13 : SliceN false s29_R s29_T (0x5555555500000000,5,[1, 2, 3, 4]) := mkSlice (w:=32) s29_B s41_B s41_L (by decide +kernel)
theorem s29_S14 : SliceN false s29_R s29_T (0x3333333300000000,5,[0, 2, 3, 4]) := mkSlice (w:=32) s29_B s38_B s38_L (by decide +kernel)
theorem s29_S15 : SliceN false s29_R s29_T (0x5555000000000000,4,[1, 2, 3]) := mkSlice (w:=48) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S16 : SliceN false s29_R s29_T (0x3333000033330000,5,[0, 2, 3, 5]) := mkSlice (w:=16) s29_B s38_B s38_L (by decide +kernel)
theorem s29_S17 : SliceN false s29_R s29_T (0x4444444444444444,4,[2, 4, 3, 5]) := mkSlice (w:=2) s29_B s34_B s34_L (by decide +kernel)
theorem s29_S18 : SliceN false s29_R s29_T (0x5500550000000000,4,[1, 2, 4]) := mkSlice (w:=40) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S19 : SliceN false s29_R s29_T (0xf000f000f000f000,7,[0, 1, 4, 5]) := mkSlice (w:=12) s29_B s54_B s54_L (by decide +kernel)
theorem s29_S20 : SliceN false s29_R s29_T (0xf000f000f000f00,5,[0, 1, 4, 5]) := mkSlice (w:=8) s29_B s50_B s50_L (by decide +kernel)
theorem s29_S21 : SliceN false s29_R s29_T (0xf0f0000,4,[0, 1, 3]) := mkSlice (w:=16) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S22 : SliceN false s29_R s29_T (0xf0f0f0f00000000,5,[0, 1, 3, 4]) := mkSlice (w:=32) s29_B s38_B s38_L (by decide +kernel)
theorem s29_S23 : SliceN false s29_R s29_T (0x3000300030003000,4,[0, 4, 5]) := mkSlice (w:=12) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S24 : SliceN false s29_R s29_T (0xf0000000f0,4,[0, 1, 5]) := mkSlice (w:=4) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S25 : SliceN false s29_R s29_T (0xf0f0f0f0f0f0f0f,7,[0, 1, 3, 4, 5]) := mkSlice (w:=0) s29_B s49_B s49_L (by decide +kernel)
theorem s29_S26 : SliceN false s29_R s29_T (0xffff0000ffff,7,[0, 1, 5, 2, 3]) := mkSlice (w:=0) s29_B s49_B s49_L (by decide +kernel)
theorem s29_S27 : SliceN false s29_R s29_T (15728880,4,[0, 1, 4]) := mkSlice (w:=4) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S28 : SliceN false s29_R s29_T (16711680,4,[0, 1, 2]) := mkSlice (w:=16) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S29 : SliceN false s29_R s29_T (0xff000000ff00,5,[0, 1, 5, 2]) := mkSlice (w:=8) s29_B s38_B s38_L (by decide +kernel)
theorem s29_S30 : SliceN false s29_R s29_T (0x3333000000000000,4,[0, 2, 3]) := mkSlice (w:=48) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S31 : SliceN false s29_R s29_T (0xf000f00,4,[0, 1, 4]) := mkSlice (w:=8) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S32 : SliceN false s29_R s29_T (0xf0000000f000,4,[0, 1, 5]) := mkSlice (w:=12) s29_B s39_B s39_L (by decide +kernel)
theorem s29_S33 : SliceN false s29_R s29_T (0xff00000000,4,[0, 1, 2]) := mkSlice (w:=32) s29_B s39_B s39_L (by decide +kernel)
def s29_zAt : Nat → SliceD
  | 0 => (0x3333333333333333,8,[0,2,3,4,5])
  | 1 => (0xf0f0f0f0f0f0f0f0,8,[0,1,4,5,3])
  | 2 => (0x5555555555555555,7,[1,2,4,3,5])
  | 3 => (0x3030303030303030,5,[0,4,5,3])
  | 4 => (0x5000500050005000,4,[1,4,5])
  | 5 => (0xffff0000ffff0000,8,[0,1,2,3,5])
  | 6 => (0xffff0000,5,[0,1,2,3])
  | 7 => (0x3300330033003300,5,[0,4,5,2])
  | 8 => (0xffff000000000000,7,[0,1,2,3])
  | 9 => (0xff00ff00ff00ff00,8,[0,1,4,5,2])
  | 10 => (0xffff00000000,5,[0,1,2,3])
  | 11 => (0xffffffff00000000,8,[0,1,2,3,4])
  | 12 => (0x5555000055550000,5,[1,2,3,5])
  | 13 => (0x5555555500000000,5,[1,2,3,4])
  | 14 => (0x3333333300000000,5,[0,2,3,4])
  | 15 => (0x5555000000000000,4,[1,2,3])
  | 16 => (0x3333000033330000,5,[0,2,3,5])
  | 17 => (0x4444444444444444,4,[2,4,3,5])
  | 18 => (0x5500550000000000,4,[1,2,4])
  | 19 => (0xf000f000f000f000,7,[0,1,4,5])
  | 20 => (0xf000f000f000f00,5,[0,1,4,5])
  | 21 => (0xf0f0000,4,[0,1,3])
  | 22 => (0xf0f0f0f00000000,5,[0,1,3,4])
  | 23 => (0x3000300030003000,4,[0,4,5])
  | 24 => (0xf0000000f0,4,[0,1,5])
  | 25 => (0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5])
  | 26 => (0xffff0000ffff,7,[0,1,5,2,3])
  | 27 => (15728880,4,[0,1,4])
  | 28 => (16711680,4,[0,1,2])
  | 29 => (0xff000000ff00,5,[0,1,5,2])
  | 30 => (0x3333000000000000,4,[0,2,3])
  | 31 => (0xf000f00,4,[0,1,4])
  | 32 => (0xf0000000f000,4,[0,1,5])
  | 33 => (0xff00000000,4,[0,1,2])
  | _ => (0,0,[])
theorem s29_Y : ∀ i < 34, SliceN false s29_R s29_T (s29_zAt i) := by
  intro i hi; interval_cases i
  · exact s29_S0
  · exact s29_S1
  · exact s29_S2
  · exact s29_S3
  · exact s29_S4
  · exact s29_S5
  · exact s29_S6
  · exact s29_S7
  · exact s29_S8
  · exact s29_S9
  · exact s29_S10
  · exact s29_S11
  · exact s29_S12
  · exact s29_S13
  · exact s29_S14
  · exact s29_S15
  · exact s29_S16
  · exact s29_S17
  · exact s29_S18
  · exact s29_S19
  · exact s29_S20
  · exact s29_S21
  · exact s29_S22
  · exact s29_S23
  · exact s29_S24
  · exact s29_S25
  · exact s29_S26
  · exact s29_S27
  · exact s29_S28
  · exact s29_S29
  · exact s29_S30
  · exact s29_S31
  · exact s29_S32
  · exact s29_S33
noncomputable def s29_cT : BTree (Nat × List (Nat × Nat × Nat)) := TN (TN (TN (TN (
  TL [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(1,0,2)]),(6,[]),(7,[])]) (
  TL [(5,[(1,0,1),(1,0,3)]),(0,[(0,0,2),(0,2,3)]),(31,[]),(1,[(1,0,1),(1,1,3)]),(11,[(1,0,1),(1,1,2)]),(5,[(1,1,2)]),(11,[(1,1,2)]),(5,[(1,1,3)])])) (TN (
  TL [(19,[(1,2,3)]),(0,[(0,1,3)]),(25,[(0,0,1)]),(26,[(0,0,1)]),(19,[(1,0,2)]),(0,[(0,1,3),(1,5,0)]),(0,[(0,1,4)]),(19,[(1,0,3)])]) (
  TL [(0,[(0,2,3),(1,5,0)]),(19,[(1,1,3)]),(8,[(1,1,3)]),(8,[(1,1,3),(1,2,3)]),(1,[(1,0,3),(1,2,3)]),(1,[(1,1,3),(1,2,3)]),(19,[(1,1,3),(1,2,3)]),(0,[(0,1,4),(1,0,5),(0,6,2)])]))) (TN (TN (
  TL [(14,[]),(15,[]),(0,[(0,0,1)]),(16,[]),(17,[]),(18,[]),(19,[]),(1,[(1,0,2)])]) (
  TL [(33,[]),(19,[(1,0,1),(1,1,2)]),(26,[]),(8,[(1,0,1),(1,1,2)]),(19,[(1,0,1),(1,1,3)]),(8,[(1,0,1),(1,1,3)]),(0,[(0,2,4)]),(0,[(0,0,1),(0,5,4)])])) (
  TL [(27,[]),(1,[(1,0,1),(1,0,3)]),(11,[(1,0,1),(1,0,2)]),(19,[(1,0,1),(1,0,3)]),(8,[(1,0,1),(1,0,2)]),(8,[(1,0,1),(1,4,2)]),(0,[(0,0,2)]),(28,[])]))) (TN (TN (TN (
  TL [(5,[(1,0,3)]),(8,[]),(9,[]),(10,[]),(11,[(1,0,2)]),(8,[(1,0,2)]),(12,[]),(13,[])]) (
  TL [(1,[(1,0,1),(1,0,3),(1,1,3)]),(8,[(1,0,1),(1,0,3)]),(32,[]),(26,[(1,0,1),(0,5,3)]),(25,[(1,0,1),(0,5,2)]),(25,[(1,0,1),(0,5,3)]),(0,[(0,0,3)]),(25,[])])) (TN (
  TL [(0,[(0,1,4),(1,5,0)]),(19,[(1,0,1)]),(26,[(1,0,1)]),(11,[(1,0,1)]),(5,[(1,0,1)]),(25,[(1,0,1)]),(1,[(1,0,1),(1,0,2)]),(5,[(1,0,1),(1,0,2)])]) (
  TL [(0,[(0,3,2),(1,0,5),(0,6,1)]),(19,[(1,0,3),(1,0,2)]),(8,[(1,0,2),(1,0,3)]),(8,[(1,0,3)])]))) (TN (TN (
  TL [(20,[]),(1,[(1,0,3)]),(21,[]),(22,[]),(23,[]),(5,[(1,2,3)]),(24,[]),(1,[(1,2,3)])]) (
  TL [(9,[(1,1,2)]),(0,[(0,2,3)]),(19,[(1,1,2)]),(1,[(1,1,3)]),(1,[(1,0,3),(1,1,3)]),(5,[(1,0,3),(1,1,3)]),(8,[(1,1,2)]),(8,[(1,2,3)])])) (
  TL [(29,[]),(0,[(0,0,4)]),(9,[(1,0,1),(1,0,2)]),(1,[(1,0,1),(1,5,3)]),(19,[(1,0,1),(1,0,2)]),(19,[(1,0,1),(1,4,2)]),(8,[(1,0,1)]),(30,[])])))
noncomputable def s29_cAt (i : Nat) : Nat × List (Nat × Nat × Nat) := s29_cT.get (0,[]) i
noncomputable def s29_cutAt (i : Nat) : CutV := mkCutF false s29_zAt (s29_cAt i)
noncomputable def s29_kwT : BTree KwD := TN (TN (TN (TN (TN (TN (
  TL [(3,20,18,21,17,22),(37,28,36,21,5,60),(21,44,20,37,5,60),(38,28,36,22,6,60),(22,44,20,38,6,60),(60,5,28,37,44,21),(21,18,20,3,17,22),(21,42,20,41,5,26)]) (
  TL [(21,42,5,26,52,3),(3,52,2,21,17,38),(21,18,17,22,6,3),(21,42,17,38,13,26),(21,6,13,22,20,3),(3,20,2,21,9,22),(22,9,20,3,6,25),(3,36,2,37,9,38)])) (TN (
  TL [(60,42,56,38,44,26),(22,5,6,21,20,3),(21,6,5,22,20,3),(25,18,24,3,17,26),(21,18,52,3,17,22),(60,17,24,21,52,25),(25,18,56,3,17,26),(26,17,56,3,18,25)]) (
  TL [(37,28,5,60,44,21),(41,28,10,21,9,60),(21,2,20,3,17,38),(60,9,56,37,44,25),(41,28,18,21,17,60),(60,17,56,21,28,41),(37,6,20,3,5,38),(25,6,20,3,5,26)]))) (TN (TN (
  TL [(60,6,44,3,13,38),(22,5,17,3,6,21),(41,50,42,3,33,26),(41,6,44,3,9,38),(3,28,2,25,1,26),(26,17,24,3,18,25),(25,18,17,26,28,3),(60,14,28,38,44,26)]) (
  TL [(3,36,6,37,1,38),(3,36,18,37,1,38),(26,5,24,3,42,21),(41,52,33,60,44,21),(3,20,18,21,1,22),(3,20,2,21,5,22),(22,5,14,21,20,3),(3,20,10,21,1,22)])) (
  TL [(25,6,56,3,9,22),(26,5,56,3,10,21),(3,28,2,25,1,22),(25,6,9,22,24,3),(3,44,2,41,5,60),(60,5,44,3,14,37),(3,52,2,21,33,22),(22,49,52,3,18,21)]))) (TN (TN (TN (
  TL [(22,44,20,38,5,60),(38,28,5,60,36,22),(60,17,56,21,52,25),(26,52,17,60,24,22),(60,5,44,3,28,37),(21,42,20,41,17,38),(21,42,5,26,20,41),(60,5,28,37,52,41)]) (
  TL [(21,10,13,26,20,3),(25,10,9,26,28,3),(21,10,20,3,9,26),(26,9,24,3,10,21),(21,42,17,38,9,26),(37,42,44,3,33,38),(25,42,56,3,9,26),(3,56,1,26,34,25)])) (TN (
  TL [(60,17,28,41,56,21),(37,28,5,60,36,21),(60,6,44,22,28,38),(38,28,6,60,36,22),(25,44,28,37,9,60),(41,28,9,60,44,21),(25,44,28,3,9,60),(41,28,9,60,44,3)]) (
  TL [(25,42,9,26,24,41),(37,18,36,3,33,22),(60,1,44,21,28,41),(41,28,1,60,2,21),(38,1,36,3,2,37),(60,17,28,37,52,25),(60,49,56,37,52,25)]))) (TN (TN (
  TL [(38,5,52,3,6,37),(37,6,5,38,36,3),(3,28,2,21,9,22),(21,6,20,3,5,22),(37,6,36,3,5,38),(22,9,28,3,6,25),(38,9,44,3,6,41),(22,56,36,25,17,60)]) (
  TL [(26,36,42,21,24,22),(41,52,40,21,5,60),(41,52,40,21,33,60),(21,2,1,22,20,3),(38,24,36,22,42,21),(21,42,24,38,5,22),(22,1,20,3,2,21),(41,52,6,21,5,60)])) (
  TL [(37,6,44,3,5,38),(25,52,17,60,28,21),(37,2,52,3,5,38),(38,5,33,3,2,37),(37,18,33,22,5,38),(3,28,18,21,1,26),(26,5,24,3,10,21),(21,10,5,26,20,3)])))) (TN (TN (TN (TN (
  TL [(21,34,20,3,17,38),(21,42,20,3,5,26),(41,56,44,26,42,60),(60,42,56,41,44,26),(25,44,9,60,28,41),(41,52,44,37,33,60),(25,52,28,21,17,60),(41,24,44,25,9,60)]) (
  TL [(3,24,2,25,9,26),(38,24,52,22,2,60),(38,28,52,22,6,60),(3,44,10,37,1,38),(21,42,17,38,28,3),(3,36,34,37,1,38),(21,42,52,3,5,26),(26,33,24,3,18,41)])) (TN (
  TL [(41,18,42,3,33,26),(41,28,33,22,5,60),(41,6,5,38,42,3),(21,56,5,25,17,60),(60,18,56,22,44,3),(60,33,52,41,44,21),(60,33,44,21,56,37),(41,6,42,3,9,22)]) (
  TL [(41,28,44,21,9,60),(25,44,9,60,28,37),(41,28,40,21,9,60),(37,10,20,3,9,38),(25,10,20,3,9,26),(38,9,20,3,10,37),(26,9,20,3,10,25),(21,44,5,60,20,37)]))) (TN (TN (
  TL [(3,36,2,37,1,38),(22,17,52,3,18,21),(21,18,17,22,52,3),(60,6,28,3,13,22),(21,44,52,3,5,60),(22,44,52,38,6,60),(60,18,56,22,52,26),(60,6,52,26,28,38)]) (
  TL [(38,33,36,3,2,37),(22,33,52,3,2,21),(60,2,56,38,44,22),(3,24,2,21,1,26),(21,6,20,3,1,22),(22,1,52,3,6,21),(60,33,56,37,44,21),(25,10,56,3,9,26)])) (
  TL [(21,42,52,3,17,38),(38,17,44,3,42,21),(22,44,6,60,20,38),(25,6,13,22,24,3),(38,17,36,3,34,21),(3,44,6,41,1,38),(41,6,9,38,44,3),(3,28,6,25,1,22)]))) (TN (TN (TN (
  TL [(21,42,20,3,17,38),(25,52,24,21,17,60),(22,56,20,26,18,60),(26,52,24,22,18,60),(3,20,6,21,5,22),(41,6,40,3,9,38),(41,6,42,3,9,38),(22,5,20,3,6,21)]) (
  TL [(38,33,36,3,34,37),(22,5,20,3,2,21),(60,34,56,38,44,22),(3,44,2,37,9,38),(38,56,44,26,34,60),(26,9,56,3,10,25),(21,2,20,3,5,26),(60,34,56,38,44,26)])) (
  TL [(38,33,52,3,34,37),(37,34,33,38,52,3),(60,18,28,38,52,26),(3,52,2,21,1,22),(21,6,52,3,5,22),(22,5,52,3,6,21),(60,13,44,21,28,41),(3,44,42,37,1,38)])) (TN (TN (
  TL [(22,5,28,3,6,21),(21,6,5,22,28,3),(3,28,2,21,1,22),(21,18,28,3,17,22),(21,6,28,3,5,22),(22,17,28,3,18,21),(60,9,52,41,44,25),(60,6,52,3,28,38)]) (
  TL [(41,52,40,21,1,60),(41,52,2,21,1,60),(60,1,56,37,44,21),(41,52,1,60,40,21),(37,18,36,3,17,38),(38,17,36,3,18,37),(60,17,24,37,44,21),(37,56,52,21,33,60)])) (
  TL [(21,56,20,25,17,60),(3,52,1,22,18,37),(37,18,52,3,33,22),(22,17,18,21,5,3),(3,52,18,37,1,22),(22,17,5,3,18,21),(37,18,33,22,36,3),(3,36,2,37,33,38)]))))) (TN (TN (TN (TN (TN (
  TL [(22,17,20,3,18,21),(21,42,17,38,5,26),(60,5,44,21,28,37),(3,24,42,25,33,26),(21,42,28,3,17,38),(21,42,28,3,5,26),(22,33,20,3,18,37),(3,20,34,21,33,22)]) (
  TL [(22,9,52,3,6,25),(41,28,34,21,33,22),(22,33,28,41,18,37),(21,2,20,3,1,22),(60,9,56,21,28,41),(41,28,9,60,34,21),(21,42,5,26,20,3),(3,24,10,25,1,26)])) (TN (
  TL [(60,17,56,21,20,25),(37,18,33,22,42,3),(60,6,56,3,44,22),(21,44,5,60,17,37),(41,18,42,3,33,22),(60,5,56,37,52,41),(60,5,52,41,44,21),(60,5,44,21,56,37)]) (
  TL [(38,5,20,3,6,37),(26,5,20,3,6,25),(60,5,56,37,44,25),(37,18,20,3,17,38),(25,18,20,3,17,26),(38,17,20,3,18,37),(26,17,20,3,18,25),(60,17,56,37,44,25)]))) (TN (TN (
  TL [(41,18,56,3,33,26),(3,52,6,37,1,38),(41,14,42,3,9,38),(3,28,18,21,1,22),(3,52,6,21,1,22),(3,20,2,21,1,22),(21,18,17,22,20,3),(37,6,5,38,52,3)]) (
  TL [(21,42,17,38,20,3),(3,36,10,37,1,38),(21,42,17,38,52,3),(26,9,28,3,10,25),(25,10,9,26,24,3),(3,44,34,37,9,38),(3,44,2,37,33,38),(37,2,36,3,33,38)])) (
  TL [(3,56,2,25,33,26),(26,33,56,3,18,41),(25,6,24,3,9,22),(25,44,24,41,9,60),(41,28,9,60,40,25),(3,24,2,25,5,26),(25,42,24,3,9,26),(41,6,5,38,40,3)]))) (TN (TN (TN (
  TL [(25,52,17,60,24,21),(37,42,36,41,33,38),(60,33,56,37,52,41),(41,52,33,60,40,21),(25,42,24,41,9,26),(60,9,44,25,28,41),(41,28,9,60,40,21),(3,20,10,21,9,22)]) (
  TL [(25,50,56,3,17,26),(3,52,34,21,1,22),(21,50,17,22,52,3),(3,44,34,37,1,38),(3,44,10,37,33,38),(3,24,2,25,1,22),(37,34,36,3,33,38),(21,2,52,3,5,22)])) (
  TL [(60,9,56,21,44,25),(60,9,28,41,56,21),(26,52,28,22,18,60),(60,33,42,37,44,3),(60,17,44,3,52,25),(60,18,52,26,42,22),(38,17,52,3,34,21),(37,18,33,22,52,3)])) (TN (TN (
  TL [(60,5,56,37,44,21),(60,5,52,3,44,21),(60,9,56,3,42,25),(60,6,42,22,28,38),(60,5,28,37,56,3),(3,56,2,41,1,26),(41,18,33,26,40,3),(3,24,2,25,1,26)]) (
  TL [(37,2,36,3,1,38),(60,1,56,37,52,41),(41,52,1,60,2,21),(60,1,52,41,44,21),(60,1,44,21,56,37),(41,52,44,21,1,60),(37,56,52,21,1,60),(41,52,1,60,56,21)])) (
  TL [(3,36,6,37,5,38),(21,6,5,22,52,3),(3,36,34,37,33,38),(22,33,52,3,18,37),(21,34,17,38,52,3),(3,56,1,26,18,41),(26,17,18,25,9,3),(3,24,18,25,1,26)])))) (TN (TN (TN (TN (
  TL [(60,5,24,37,44,21),(25,44,9,60,24,41),(41,28,56,25,9,60),(26,44,24,38,9,60),(22,56,20,26,17,60),(3,40,20,41,1,60),(60,5,56,3,28,37),(60,5,56,3,44,21)]) (
  TL [(3,56,34,25,1,26),(25,50,17,26,56,3),(3,44,1,38,10,37),(38,17,34,21,36,3),(26,5,10,21,24,3),(26,9,24,3,2,25),(25,2,9,26,28,3),(26,9,24,3,10,25)])) (TN (
  TL [(41,52,9,22,17,60),(41,18,17,26,42,3),(26,5,18,41,42,21),(60,9,56,37,28,41),(60,9,28,41,44,25),(60,9,44,25,56,37),(60,17,56,21,44,25),(60,17,44,25,28,41)]) (
  TL [(25,6,24,3,5,26),(26,5,24,3,6,25),(60,5,56,21,36,25),(25,44,28,21,9,60),(21,10,20,3,9,22),(22,9,20,3,10,21),(60,9,56,21,36,25),(26,5,10,21,28,3)]))) (TN (TN (
  TL [(21,44,52,37,5,60),(21,56,28,3,17,60),(22,56,28,26,18,60),(3,28,10,21,1,22),(21,10,28,3,5,26),(26,17,28,3,18,25),(25,18,17,26,24,3),(3,52,2,37,1,38)]) (
  TL [(22,1,20,3,6,25),(60,33,56,37,44,25),(26,52,18,60,24,22),(41,52,44,21,5,60),(21,44,5,60,52,37),(41,52,44,21,33,60),(21,44,1,60,52,37),(21,42,17,22,36,26)])) (
  TL [(25,6,9,22,28,3),(3,56,18,41,1,26),(41,18,33,26,56,3),(3,44,1,38,6,41),(38,5,6,37,33,3),(26,5,56,3,42,21),(26,17,18,25,24,3),(3,36,2,37,17,38)]))) (TN (TN (TN (
  TL [(38,5,6,37,36,3),(3,44,2,41,1,38),(38,5,36,3,6,37),(41,6,9,38,40,3),(22,42,18,38,6,26),(38,5,33,3,6,37),(26,17,9,3,18,25),(60,18,56,3,49,26)]) (
  TL [(25,10,24,3,9,26),(21,14,28,3,5,22),(60,50,56,38,52,26),(26,5,24,3,14,21),(22,17,52,3,50,21),(21,56,28,25,17,60),(3,24,6,25,1,26),(3,56,1,26,42,25)])) (
  TL [(37,42,33,38,44,3),(3,56,42,25,1,26),(25,42,9,26,56,3),(60,17,56,21,28,3),(60,5,28,3,14,21),(3,56,2,25,1,26),(25,18,17,26,56,3),(37,18,44,3,33,22)])) (TN (TN (
  TL [(25,6,42,3,9,22),(21,18,17,22,28,3),(60,42,56,22,36,26),(60,17,50,21,52,3),(21,42,5,26,17,38),(3,44,2,37,1,38),(38,17,44,3,34,21),(37,18,33,22,44,3)]) (
  TL [(41,52,33,60,56,21),(37,24,36,21,33,60),(21,34,20,3,33,22),(38,24,36,22,34,60),(22,33,20,3,34,21),(60,33,24,37,44,21),(3,36,2,21,1,38),(3,24,42,25,1,26)])) (
  TL [(21,2,17,38,20,3),(3,28,2,21,13,22),(22,13,28,3,6,21),(25,6,28,3,9,22),(3,20,2,21,17,22),(3,20,6,21,1,22),(3,28,2,21,1,26),(21,34,52,3,17,38)])))))
noncomputable def s29_kwAt (i : Nat) : KwD := s29_kwT.get (0,0,0,0,0,0) i
noncomputable def s29_kcT : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0,1,2,3,4,5],[0,6,7,8,4,9],[0,7,1,4,3,10],[11,12,13,14,4,9],[15,16,17,14,4,9],[15,17,1,4,3,10],[18,19,20],[23,24,25]]) (
  TL [[272,6,99,90,101,9],[100,5,130],[6,34,94],[275,212,276],[91,8,276],[277,255,278,8,55,9],[254,279,110],[114,112,130]])) (TN (
  TL [[185,55,186],[187,188,124],[189,135,190],[125,191,192,126,193,9],[194,55,195],[196,197,59],[198,199,78],[200,201,94]]) (
  TL [[77,302,99,304,344,345],[272,6,312,90,287,128],[272,6,99,90,250,9],[111,6,17,117,322,9],[50,86,346],[347,142,348],[349,149,350],[8,351,352]]))) (TN (TN (
  TL [[114,115,116,117,112,9],[114,117,121],[123,105,124],[125,126,127],[8,9,129],[6,9,130],[77,6,131,8,69,34],[77,6,99,8,55,9]]) (
  TL [[320,2,100,221,58,10],[275,12,13,81,221,9],[80,17,100,221,58,10],[321,81,82],[179,81,78],[80,81,78],[185,230,186],[111,48,99,209,230,9]])) (TN (
  TL [[77,230,231],[232,181,233],[234,235,236],[237,72,238],[239,240,131,209,69,34],[111,112,130],[241,242,243],[244,245,175]]) (
  TL [[6,131,388,158,389,159],[77,390,391,392,393,394],[77,395,396,397,398,399],[400,156,401],[402,156,332],[77,403,404,405,406,387],[77,267,312,358,287,168],[1,5,407]])))) (TN (TN (TN (
  TL [[48,34,40],[55,10,56],[57,58,59],[68,69,70],[77,8,78],[57,58,79],[80,81,82],[91,12,92,8,55,9]]) (
  TL [[77,6,290,8,291,292],[183,293,294,8,55,9],[295,296,222],[297,8,298],[299,208,296,209,69,34],[300,12,92,235,85,9],[80,55,233],[194,55,233]])) (TN (
  TL [[111,55,211],[57,212,78],[213,61,214],[215,65,216],[111,55,195],[111,55,113],[194,202,53,55,58,10],[217,62,218]]) (
  TL [[366,361,367],[368,363,355],[360,369,267,361,370,363],[360,361,371],[77,372,6,373,8,374],[375,42,376],[302,42,43],[77,377,378,379,380,381]]))) (TN (TN (
  TL [[42,149,150],[54,152,153],[39,154,10],[155,156,157],[158,159,160],[2,10,161],[4,162,163],[164,45,165]]) (
  TL [[325,99,100,55,58,10],[4,162,56],[8,9,326],[327,212,328],[329,8,330],[312,45,46],[77,331,332],[333,255,278,90,101,9]])) (TN (
  TL [[252,8,78],[253,99,100,55,58,10],[254,230,130],[255,9,256],[257,174,258],[99,10,97],[2,10,97],[6,259,260]]) (
  TL [[242,60,216],[417,60,195],[267,418,419],[77,360,131,420,69,421],[183,304,184],[77,302,131,304,69,422],[317,34,40],[132,9,233]]))))) (TN (TN (TN (TN (
  TL [[32,10,33],[28,34,35],[37,9,38],[1,39,40],[41,42,43],[44,45,46],[47,48,49,50,51,34],[52,37,49,50,51,34]]) (
  TL [[280,69,281],[282,12,283],[80,6,17,81,221,9],[77,96,97],[212,9,284],[77,285,286],[77,287,288],[77,287,289]])) (TN (
  TL [[202,10,59],[203,45,59],[202,45,204],[205,112,113],[206,45,204],[57,58,207],[125,208,134,209,69,34],[8,60,210]]) (
  TL [[353,142,130],[354,149,355],[356,357,129],[77,302,267,304,358,342],[100,359,99,141,104,142],[360,361,362],[361,363,364],[365,363,350]]))) (TN (TN (
  TL [[111,117,121],[68,81,82],[111,132,131,81,69,133],[77,6,134,8,135,136],[137,138,139],[141,142,143],[144,145,146],[147,148,120]]) (
  TL [[111,322,130],[232,170,323],[247,6,99,199,85,9],[253,55,130],[253,96,79],[277,8,236],[80,69,110],[324,8,78]])) (TN (
  TL [[77,58,79],[80,8,246],[247,235,78],[247,6,99,235,85,9],[247,235,248],[77,100,99,58,55,5],[249,250,130],[251,162,214]]) (
  TL [[77,99,408,55,409,410],[77,302,312,304,287,128],[411,45,165],[77,412,312,413,287,414],[383,12,13,8,55,9],[77,99,100,55,58,10],[174,9,415],[41,60,416]])))) (TN (TN (TN (
  TL [[68,93,94],[95,96,97],[98,99,100,101,102,10],[68,93,70],[106,107,108],[109,69,110],[111,112,113],[95,96,79]]) (
  TL [[301,302,303,304,305,306],[307,6,99,308,309,9],[77,302,310,304,55,311],[271,12,312,8,287,128],[271,12,313,8,55,9],[76,316,298],[318,112,113],[319,294,284]])) (TN (
  TL [[219,67,220],[57,206,53,221,58,10],[111,58,59],[50,86,222],[223,81,82],[111,116,224,55,58,10],[52,170,225],[77,6,226,8,227,228]]) (
  TL [[77,100,99,58,55,24],[80,8,82],[365,154,348],[382,81,78],[131,154,130],[383,58,384],[385,156,332],[386,385,312,155,387,156]]))) (TN (TN (
  TL [[166,45,167],[168,45,169],[171,172,173],[95,174,175],[77,176,177],[179,81,82],[80,132,180,81,181,9],[183,8,184]]) (
  TL [[98,6,99,90,101,9],[334,6,99,235,85,9],[77,100,99,58,55,104],[247,335,267,336,337,338],[320,58,97],[254,181,130],[339,302,340,304,341,342],[275,293,343,8,55,9]])) (TN (
  TL [[261,262,260],[247,199,78],[263,264,130],[265,266,78],[267,268,269],[6,9,270],[271,12,92,8,55,9],[111,48,131,209,69,34]]) (
  TL [[6,86,110],[6,389,419],[183,55,186],[293,9,186],[183,212,184],[185,8,184]])))))
noncomputable def s29_kcAt (i : Nat) : List Nat := s29_kcT.get [] i
def s29_permAt : Nat → List Nat
  | 0 => []
  | 1 => [3,4,2,3]
  | _ => []
noncomputable def s29_t : FTabs := ⟨108, s29_cutAt, [(3,8),(21,2097152),(25,33554432),(22,4194304),(37,0x2000000000),(26,67108864),(60,0x1000000000000000),(38,0x4000000000),(41,0x20000000000)], 423, s29_kwAt, 254, s29_kcAt, 2, s29_permAt⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_W : FTabsP false s29_R s29_T s29_t :=
  ⟨cutsGoodF s29_Y (by decide +kernel),
   by decide +kernel,
   fun i hi => span_ok (by decide +kernel : span (fun j => kwOK s29_T (s29_kwAt j)) 423 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => (s29_kcAt j).all (fun e => Nat.blt e 423)) 254 0 = true) i (Nat.zero_le i) hi,
   fun i hi => span_ok (by decide +kernel : span (fun j => symOK s29_T (s29_permAt j)) 2 0 = true) i (Nat.zero_le i) hi⟩
def s29_st4 (_ : Nat) : List Nat := []
theorem s29_I4 : LevelNF false s29_T 4 0 s29_st4 := by intro j hj; omega
noncomputable def s29_stT5 : BTree (Nat × Nat) := 
  TL [(0x7045044002001,21),(0x1802b02a010001,66)]
noncomputable def s29_st5 (i : Nat) : List Nat := getW swAt (s29_stT5.get (0,0) i)
noncomputable def s29_hT5 : BTree (List Nat) := 
  TL [[253957],[90117,4313612]]
noncomputable def s29_h5 (i : Nat) : List Nat := s29_hT5.get [] i
noncomputable def s29_chk5 (j : Nat) : Bool := stOKF false s29_T s29_t 4 0 s29_st4 (s29_st5 j) (s29_h5 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C5 : sp s29_chk5 2 0 := span_ok (by decide +kernel)
theorem s29_I5 : LevelNF false s29_T 5 2 s29_st5 := levelStepF s29_B s29_W s29_I4 s29_C5
noncomputable def s29_stT6 : BTree (Nat × Nat) := TN (TN (TN (
  TL [(0x2a046011001005,86020),(0x2c00302b002001,28743),(0x1800302b002001,28744),(0x49003010002001,28746),(0x1c049010011002,28676),(0x4b003010002001,28676),(0x4904c010002001,28676),(0x4d003010002001,28676)]) (
  TL [(0x1400305b002001,86023),(0x1800305c002001,86020),(0x701400305d002,21),(0x401d003002001,385044),(0x5f02c02b002001,96),(0x6102c02a002001,0),(0x1802b02a002001,66)])) (
  TL [(0x4a055003010002,86023),(0x56045010002001,86023),(0x4a003044002001,86023),(0x1c00302b010002,356356),(0x401c003010002,87),(0x14004003010002,88),(0x4019046011002,21),(0x7054011002001,21)])) (TN (
  TL [(0x49003010002001,28750),(0x4904f010002001,28676),(0x49003010002001,28752),(0x4a051010002001,86023),(0x4a003052002001,86023),(0x49003010002001,339972),(0x49003010002001,28756),(0x4a013010002001,86023)]) (
  TL [(0x4059011002001,21),(0x4d04c010002001,28676),(0x14003052002001,86023),(0x7014003052002,21),(0x2b02a010002001,180248),(0x402b02a010001,28738),(0x1800302b010001,28738),(0x5a00402b002001,0)]))
noncomputable def s29_st6 (i : Nat) : List Nat := getW swAt (s29_stT6.get (0,0) i)
noncomputable def s29_hT6 : BTree (List Nat) := TN (TN (TN (
  TL [[0,0xfb482003f7203],[0x10012005,0xff444403e9a0d],[0x10012005,0xff444403e9a0c],[0x1f01b005],[0x1b034004],[54,0x102842c03f3100],[16402,4141326],[110610,4247822]]) (
  TL [[5],[0x1b00a043,4399619],[0x1f01200f,0x100e21c03ea0c2],[7,0xff48080403a00,4174096],[0x101701901d00500c,22,0x128060c03f3181,0xfcc61403e9984,0xfcc61c03f3186,4106632],[0x3100c007,0x10be50003e9840,20978053],[0x501f00701601b,0x50068303a99980]])) (
  TL [[0x3d01f014],[0x1f03e03d005,61442316],[0x1f01b03d005,61442319],[0x701b040,4270593],[0x701b035005,0x102021403fa0c2],[0x4a00c01f016,0x100e018041c0c3],[311374,4116674],[315413,4209038]])) (TN (
  TL [[0x1f01b012],[0x11004010],[0x1101c010],[0x39008005],[0x1f01b03b005],[0x3601b035012],[49,0x102842c03e9900],[0,0xfba43003f5900,4245773]]) (
  TL [[0x4c04e015],[110610,4247822],[5],[0x1601f00f,0x100e21c03ea0c2,4384971],[0x1600700c,0x10be8483a99a0a],[90117,61446419],[0x55056005,0xea66444041d20c],[0x3101b005,0x11c4518040d046]]))
noncomputable def s29_h6 (i : Nat) : List Nat := s29_hT6.get [] i
noncomputable def s29_chk6 (j : Nat) : Bool := stOKF false s29_T s29_t 5 2 s29_st5 (s29_st6 j) (s29_h6 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C6_0 : sp s29_chk6 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C6_1 : sp s29_chk6 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C6_2 : sp s29_chk6 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C6_3 : sp s29_chk6 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C6_4 : sp s29_chk6 7 32 := span_ok (by decide +kernel)
theorem s29_C6 : sp s29_chk6 39 0 := (range_split s29_C6_0 (range_split s29_C6_1 (range_split s29_C6_2 (range_split s29_C6_3 s29_C6_4))))
theorem s29_I6 : LevelNF false s29_T 6 39 s29_st6 := levelStepF s29_B s29_W s29_I5 s29_C6
noncomputable def s29_stT7 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (
  TL [(0x4062003002001,7),(0x4049003010005,86023),(0x4049003010005,7),(0x3046011001005,0x15007004),(0x2a010011001005,0x15007004),(0x2b010011001005,0x15007004),(0x4063003010001,86023),(0x4019003010005,86023)]) (
  TL [(0x90004003002001,7),(0x4a049003002001,7),(0x4a003020002001,86023),(0x4049003002001,87),(0x4a00308e002001,0x15007004),(0x4a00308e002001,86023),(0x4091003002001,7),(0x4a00300a002001,86023)])) (TN (
  TL [(0x18003010002079,86023),(0x18003020002001,86023),(0x1c003010002001,0x6a007004),(0x401c003010002,434183),(0x302b010002001,0x700407a),(0x7b02b010002001,86023),(0x7c010011002001,86023),(0x7d010011002001,86020)]) (
  TL [(0x9d00402b002001,7),(0x1c08d003002001,28676),(0xe08109e002001,86023),(0x9d02c003002001,7),(0x6100402a002001,21),(0x1802b02a002001,44),(0x402b02a002001,28738),(0x5401c003002001,86023)]))) (TN (TN (
  TL [(0x3010011002001,0x1500704a),(0x6c04c010002001,0x15007004),(0x6d003010002001,0x15007004),(0x49003010002001,0x6e007004),(0x6c003010002001,0x1500704e),(0x6c003010002001,0x6f007004),(0x3010017002001,0x1500704a),(0x6c04f010002001,0x15007004)]) (
  TL [(0x3002095001038,0x15007014),(0x18085002001038,21),(0x308e096002001,0x15007018),(0x400308e002001,618503),(0x9800308e002001,86023),(0x400308e002001,626695),(0x400308e002001,86099),(0x400308e002001,0x15007014)])) (
  TL [(0x4082003010001,86023),(0x4083003010002,86023),(0x4084003010001,86023),(0x402b052002001,86023),(0x18003052002001,86023),(0x2c003052002001,86023),(0x14004003010002,385045),(0x1c003010002001,0x5e007004)]))) (TN (TN (TN (
  TL [(0x400302b002001,0x15007047),(0x2c064003002001,28676),(0x302b002001005,0x702c018),(0x400302b002001,28744),(0x49003010002001,0x67007004),(0x4019003010002,86023),(0x49003010002001,0x68007004),(0x1c003010002001,0x15007004)]) (
  TL [(0x94003020002001,86023),(0x401a003020001,86023),(0x302a020002001,86040),(0x4003020002001,0x15007014),(0x18003020002001,0x15007014),(0x14003020002001,86023),(0x18003020002001,385045),(0x4085020002001,86023)])) (
  TL [(0x4019010011002,86023),(0x1c010011002001,0x15007004),(0x401c010011002,86023),(0x401d010011001,86023),(0x4022011002001,86023),(0x4003010011001,0x15007042),(0x6d04c010002001,0x15007004),(0x51010017002001,86023)])) (TN (TN (
  TL [(0x49003010002001,0x7004073),(0x3010074002001,0x7004049),(0x49003010002001,0x7004022),(0x3045010002001,0x1500704a),(0x49003010002001,0x75007004),(0x4003052002001,0x15067007),(0x76003010002001,0x15007004),(0x302b010002001,356356)]) (
  TL [(0x1400400300a002,86023),(0x408500a002001,86023),(0x6200302b002001,28676),(0x1c062003002001,28676),(0x4083003002001,385031),(0x4084003002001,385031),(0x1800305d002001,86023),(0x1401800300209b,86023)])) (
  TL [(0x400302a010001,0x15007042),(0x401d01c003010,86023),(0x401c003010089,86023),(0x1c00301008a002,0x15007004),(0x400302b010002,0x15007014),(0x54003010002001,86023),(0x4013010002001,86023),(0x302b010002001,0x702c018)])))) (TN (TN (TN (TN (
  TL [(0x4064003010001,86023),(0x401c003010005,86023),(0x62049003002001,28676),(0x4064003002001,385031),(0x65004003002001,21),(0x66004003002001,7),(0x406302b002001,86023),(0x400302a002001,86087)]) (
  TL [(0x4049085002001,7),(0x7301c003002001,28676),(0x4900308a002001,28676),(0x404900308a002,7),(0x4049003002001,146),(0x4a055003002001,86023),(0x7056045002001,21),(0x18093020002001,86023)])) (TN (
  TL [(0x7e010011002001,28676),(0x707c011002001,21),(0x407d011002001,21),(0x407e011002001,7),(0x72017011002001,86023),(0x2b017011002001,0x15007004),(0x3017011002001,0x1500702c),(0x2a046011002001,86020)]) (
  TL [(0x14004013002001,86023),(0x1400401c003002,86023),(0x401c003002001,0x15007081),(0x6102c003002001,7),(0x1800302b002001,28738)]))) (TN (TN (
  TL [(0x49003010002001,0x70007004),(0x71003010002001,0x15007004),(0x6c003010002001,0x15007050),(0x4051010002001,0x15067007),(0x3072010002001,0x1500704a),(0x49003010002001,0x5e007004),(0x49003010002001,0x700401c),(0x1c049003010002,28676)]) (
  TL [(0x1400400308e002,86023),(0x1800308e002001,0x5e015004),(0x400305c002001,86023),(0x8c00308e002001,86023),(0x400309a002001,86023),(0x404d003002001,7),(0x401900300a002,86023),(0x401c00300a002,86023)])) (
  TL [(0x401c003010002,385031),(0x401d003010001,385031),(0x4086085010001,86023),(0x401a019003010,86023),(0x4019003010087,86023),(0x88003010002001,86023),(0x2b02a010002001,0x15004018),(0x2b02a010002001,0x700402c)]))) (TN (TN (TN (
  TL [(0x401c003010002,86023),(0x49003010002001,0x69007004),(0x49003010002001,0x6a007004),(0x6b003010002001,0x15007004),(0x49010011002001,0x15007004),(0x49010011002001,28676),(0x4049011002001,7),(0x6c003010002001,0x58007004)]) (
  TL [(0x400308e002001,86103),(0xe00402b002001,87),(0x5a004003002001,21),(0x1c00302b002001,356356),(0x401c003002001,87),(0x1d00302b002001,356356),(0x1800305b002001,86023),(0x308e002001038,0x15007018)])) (
  TL [(0x3010017002001,86143),(0x3010017002001,28800),(0x3010017002001,0x15007014),(0x14003010017002,86023),(0x81003010017001,86023),(0x14003017002001,86023),(0x7104f010002001,0x15007004),(0x4055003010002,86023)])) (TN (TN (
  TL [(0x3011002001038,0x15007018),(0x77003010002001,0x15007004),(0x78003010002001,0x15007004),(0x4003010002038,0x15007014),(0x18003010002038,0x15007014),(0x14003010002038,86023),(0x401a003010001,86023),(0x401d003010001,86023)]) (
  TL [(0x701400300209b,21),(0x400302b002001,385044),(0x9c004003002001,385044),(0xe01402b002001,86023),(0xe08102b002001,86023),(0x5f02c02b002001,7),(0x5f02c02b002001,0),(0x5f00402b002001,86112)])) (
  TL [(0x302b010002001,0x7042004),(0x400302b010001,28738),(0x408b010002001,86023),(0x4a00302e002001,86023),(0x8100400302e001,86023),(0x8c00302e002001,86023),(0x408d003002001,7),(0x400308e002001,585735)]))))
noncomputable def s29_st7 (i : Nat) : List Nat := getW swAt (s29_stT7.get (0,0) i)
noncomputable def s29_hT7 : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0xe005004],[0x1003010011005004,73743,0xfce22803f1886],[0x12005004,0xfce118138c085,0xfcc12003f3146,4141069],[81924,61442327],[15,0xfb482403f7a03,61442324],[0x15010005,0xfc682403f8203],[0x1200f003004005,0xfde21803ea1c2,0xfea22403f6087],[0x12001003005,0xfb422403ed086]]) (
  TL [[0x1f016005],[0x1b01f005007,61454656],[0x101f01b01200500f,40967],[28677],[0x503e00803d01f],[0xa00701f01b014,0xfd673003f59c3,4167693],[0x1f01d004,0xfcc50803eb842],[0x100700501b01f014,10]])) (TN (
  TL [[0x101901201400500f,42,0x100e23403e91c8],[0x101401201f00f005,7],[0x401c010001005],[0x101c001029049016,208900,0x102622803f2086,4141073],[0x1f00501c016],[0x101901b00502e016,75,0x10260383aae202],[20522,0xfb40440403810],[0x1504c00502a,4116497]]) (
  TL [[0x1f03801b016],[0xe007005,0xfcc61c03f31c0,4141064],[0x103101f01901b05b,28,0x10846040403980,0xfb860803e9082],[110614],[0x3101900700c,0x10cc50003e9840,61593869],[0x1700a00c007,0xead250003fd040,0xeaf68303abe988],[0x100a00501600701b,31,0xeafa44c3ab5980],[0x1506803801f031,0xfcc62803f31c0]]))) (TN (TN (
  TL [[0,0xea7883c03f5900,0x1032450040aa12],[0x1500400f014,0xea7a46003f3110],[0x1501900100f,0xea7e460040d110],[110610,0xea7a454040d110,0xea824683a9f918],[0x1f01501b00f014,61475096],[0x1501b00f014,0xea7e460040d110],[0x1f01500f,0x100e81003e9100],[0x1b015004010011,61479192]]) (
  TL [[37,0x109081c3ab8a01,4305423],[0x100603101901200f,31,0x4f3c70813c69c1,4190537],[0x1f01402a,0x106c84c0424204],[0x101f00d01b040011,0xa00c016,4243602],[0xa00701f01b014,4151756],[0x100704303101b014,10],[0x104303104001b014,7],[0x101900c03e01f001,20,4342019]])) (
  TL [[0x2e00300c015],[16965639,0xfb422003ea8c2,0x100e65003ed00a],[0x2e019003007015,4209044],[0x4d00c051005016,0x4e7a80804149c2,0x10a223804131c7,0x4e7c44c042e8d2],[0x100701b00f02a005,22,0xfd670c3ab2983,0x100e0203ab3a03,0x100e030139fa08,0x10ba344040388d,4208851],[0xc02a005016,0x4e7c444042888e,4208850],[0x4100c016,0x109221c041c0c3,0x4e80428042488a,0x1092248042488d],[0x3601b035010005,61550865]]))) (TN (TN (TN (
  TL [[0x100f007005004016,40962,0xff445003e9a0f,61446424],[0x12007004016005,0xea6835003fd0ce],[0x10012007017005,0xea668103a9a202,0xfa684c3a9aa05,4182296],[0x16012004007005,0xea6a34c03fd0d1],[0x701f01b005004,0xea6e4680407115],[0x2b00c00102e026],[0xd00701b005004],[0x1007015019001005,4]]) (
  TL [[0x1200801f00500f],[0x101000f00c003015,31],[0x3100701200501f],[0x101500501f02b008,15],[0x3905e042,4282889],[0x1200500f,0x100e70404039c0,0xfa833003ea0c8],[0x101401f01203100f,7,20736273],[0x100c01901001600f,0xa007006,0xfca72c03ff1c7,20736274]])) (
  TL [[0x1c04c01902e,0xfb433003ed0c2,0xeaba43403ed08d],[0x2a01b015016,0x102041803f1900],[0x1901602e01b,0xfc861403f18c2,0xfc83303aae208,0xea7224403f200e,4137364],[0x1b02e015,0x100c33403ed00c,4209044],[0x1b04c02e015,0xeabe43c03ed0cf,0x100e6503ab0910],[0x15016005,0x107443803ff10c,4311317],[0x1501900f014,0xeac6460040d110],[172037,0xfb40440403810]])) (TN (TN (
  TL [[0x3c00701b004005,4141571],[110596,0x104881003f3900,0x103a84c3aa5a11],[0,0x102843403f3100,0xea8644c040e90e,0xeaa04683aa6919],[127003,0xeaa280803e9100,0xeaa685803eea0d],[0x3601b035012007,0xffc4543aab111,0xfac4683aaa117],[0x103b02f014004005,24588,61491479],[0x101501101b02e00f,16397],[0x1b00703f005,0xeab28083aab9c2,0x103472c04131c7,4243468]]) (
  TL [[0x100c00103b02b01f,90132],[0x100c019014016011,0xa007006,0xfba72c03f29c2],[0x700e005004],[0xe00700405d005,0xfcc62003f31c0],[90119,0x100e61c04039c0],[0x1601b01f007,0x100e6080403980],[0x2a00701200500f,0xeaea80c03f59c3,0xfd673004039c8,4208781],[0x1200800501f00f,0xfd661c03f59c0]])) (
  TL [[0x16015005,0xead645403ed201,61563159],[159790,0x104a7200409885,0xfcc23803ea88b,0x104a24c03f3191,4141460],[0x14001004029,0xfe822803f1886,0xfa633c03f19cc,0xfcc65003f3011],[0x4007019001029,4268300],[0x4103b004,0xff481c0403a01,0x10ba84803e920f,4344347],[0x3104d01f015,0x100e6503aaf90b],[0x2e01b04c019015,0x4e6443003ed0cc,61542669],[0x103f01902a00c007,44,0x10be84c3ab6a0b,61557016]])))) (TN (TN (TN (TN (
  TL [[0x10003004012005,0xfe021803ea9c2,0xfe822803f6887],[0x1000f003001005,0xfe822803f1886],[0xe005004],[0x100a005007016010,49170,20504851],[0x16005004],[0x16005004,20515021],[0x200f010005012,0xff424c03fd092],[0x12004005,0xff434c03fd0d1]]) (
  TL [[0x100d01b016010007,0x2100501f,0x4efa61803ff140],[0x5d01b007004005,4141504],[0x1d007004],[0x1d007004],[0x1d012007004],[0x102500501401f01b,40967,0xfba61c3aa89c0],[0x2501f00501b,0x4efe6143aa9940],[0x1200501f00f]])) (TN (
  TL [[0x1501b00502a,4208657],[0x4d02a015005004,0xfb4510040b943,0xfca52c040394a,0x102653803ed04e],[0x104c02a015005004,78,0xfb4510040b942,0xfca52c03f5949,4233549],[0x1500500401b],[84201514],[0x4d01b016,0xfb482403f2203,0x107246803ed212],[0x4d01c02a031016,0x1072460041d20a],[0x2a02d04e04c,0xfb460c3a98880,61532675]]) (
  TL [[0x1c01506901901b,0x105620803f59c0,0xfd662c03f5987,0xfd603c03f598c,4282836],[0x100c00706b06a031,56,0xfb860c03fd181,0x4fb085013eda07],[0xd01d015,0xfb88100409a00,0xfb044c3abc20e],[0x3101b019007,0x10be50003e9840,0xeaf642c1405186],[0x106300501b01f007,98,0x50148303ab6980,61597969]]))) (TN (TN (
  TL [[0x1101c010,0xea8a4683aa1915,61489435],[0x101b015019001010,4],[0x3101501c010011,61483288],[0x15039005008,0xea8e45c040e10e],[0x1f01d00401b005],[0x703601b033010,0xffc4543aa5111,4108570],[0x3c00701b004005],[0x35032007004,0xfcc30c03f3182,0x104821c3a9c886]]) (
  TL [[0x100c06102b00103d,69652,0x10222240424087,0xfd633c03f58cc,4747732],[0x1b01900a01f040,0x106c8380487203,61577489],[0x101b001003014011,0x100c00501f002019,7,61577362],[0x101601f01401b011,0xa00700600c,4108739],[0x100600c001003005,40967],[0xe01b031012007,61471040],[0x1400c00101f026],[0x1016007001031029,229396]])) (
  TL [[0x16007033,0xfc821803f30c2,0xead0428040980a,0x10d024803f3091],[0x701b054045,0x100e2280403806,0x100e24013a110a,4208786],[0x1902e00f,0x4e9280403ff001,0xffc24c03ff092],[0x2202e02b,4104331],[0x14004001026,0xfb422403ed086,0xfb434403e90cf],[0x3104d01f015,20537611],[0x1f01600700c,0xead246c0433216],[0x1f00700c016,0xead246c3ab5a0a]]))) (TN (TN (TN (
  TL [[0x101600700102e029,208946,4233354],[0x701f01b004005],[0x100701b029004005,13],[0x1001033003015004,0x3100501c],[0x1c01b01501602e,4135168],[0x400501b02a,0xea7270c138c100,0x1028344040a1cf],[0x1702a00400501b],[0x1f01c035010011,4243736]]) (
  TL [[0x100704001b014005,10],[0x3803101b005,61569294],[0x1e016005,0x11c651c040d047,61569291],[0x40007005,0x104c6183aab9c0,4247944],[57349,0x10081183aac9c0,4264262],[0xa01b031005007,0x104c6040413180,4247939],[0x100701400f00501f,200729,0xfa40303ab8983],[0x1f01402a,0x106c84c042420a]])) (
  TL [[0x1501f02a005,4116497],[0x1503102a005,4208657],[0x1f01500f,4104448],[0x5103d01f,0xfa830c0403980,0xfd632c04240c8,0x1092750040380d],[0x1f052015,4208843],[0x101500f03100501f,22,4209088],[0x1b015019010011,61479192],[0x2b00100c02e,0xfb422003ea0c2]])) (TN (TN (
  TL [[0x1b01902a,0x103884c03f5a0a],[0x1015008019026005,12319],[0x1015008019029005,67121201],[0x1f03d008],[0x4204101f,0x10548243aac202],[0x1203d01f00f,0xeab480804039c0,0xfd632c03ea0c8,4229261],[0xc015003],[0x45007019015003]]) (
  TL [[0x2501200500f,0xfa81183aba9c0,4151622],[0x7012031016,0x4fb080404249c0,61585798],[0x7012031016,0x121c62004249c0,4589705],[0x19005031016,0x4fb6804042e9c0,4120967],[0x101901f01b064031,229398,0xeaf06040409980,4120962],[0x1701901601b00c,0x4fbc61803fd940],[0x1701b01900c016,0x4fc050413ef940,0x4fc451013f0943,0x4fc851813f1985,61589832],[0x100403100501900c,2,0x129260c03f3181,0xfcc61803e9984,0xfaa62403f3188,61589777]])) (
  TL [[0x1601f01b007005],[0x56007005016,0xffc21804129c1,0x1074220041c887,0xeada34c3ab58d1],[0x1b019016015,0x100c334139a10c],[0x101f01b01200500f,40967,4151756],[0x100f05200c003015,16],[0x100c01001b01600f,0xa007006],[57349,0xfcc51803ec846],[0x100c04001b011005,7]]))))
noncomputable def s29_h7 (i : Nat) : List Nat := s29_hT7.get [] i
noncomputable def s29_chk7 (j : Nat) : Bool := stOKF false s29_T s29_t 6 39 s29_st6 (s29_st7 j) (s29_h7 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_0 : sp s29_chk7 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_1 : sp s29_chk7 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_2 : sp s29_chk7 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_3 : sp s29_chk7 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_4 : sp s29_chk7 8 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_5 : sp s29_chk7 8 40 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_6 : sp s29_chk7 8 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_7 : sp s29_chk7 8 56 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_8 : sp s29_chk7 8 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_9 : sp s29_chk7 8 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_10 : sp s29_chk7 8 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_11 : sp s29_chk7 8 88 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_12 : sp s29_chk7 8 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_13 : sp s29_chk7 8 104 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_14 : sp s29_chk7 8 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_15 : sp s29_chk7 8 120 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_16 : sp s29_chk7 8 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_17 : sp s29_chk7 8 136 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_18 : sp s29_chk7 8 144 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_19 : sp s29_chk7 8 152 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_20 : sp s29_chk7 8 160 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_21 : sp s29_chk7 8 168 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_22 : sp s29_chk7 8 176 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_23 : sp s29_chk7 8 184 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_24 : sp s29_chk7 8 192 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C7_25 : sp s29_chk7 5 200 := span_ok (by decide +kernel)
theorem s29_C7 : sp s29_chk7 205 0 := (range_split s29_C7_0 (range_split s29_C7_1 (range_split s29_C7_2 (range_split s29_C7_3 (range_split s29_C7_4 (range_split s29_C7_5 (range_split s29_C7_6 (range_split s29_C7_7 (range_split s29_C7_8 (range_split s29_C7_9 (range_split s29_C7_10 (range_split s29_C7_11 (range_split s29_C7_12 (range_split s29_C7_13 (range_split s29_C7_14 (range_split s29_C7_15 (range_split s29_C7_16 (range_split s29_C7_17 (range_split s29_C7_18 (range_split s29_C7_19 (range_split s29_C7_20 (range_split s29_C7_21 (range_split s29_C7_22 (range_split s29_C7_23 (range_split s29_C7_24 s29_C7_25)))))))))))))))))))))))))
theorem s29_I7 : LevelNF false s29_T 7 205 s29_st7 := levelStepF s29_B s29_W s29_I6 s29_C7
noncomputable def s29_stT8 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (TN (
  TL [(0x406c003002001,86175),(0xf004003002001,86175),(0x406c003002001,655367),(0x406c003010005,86023),(0x3010011001005,0x15007004),(0x302a010001005,0x15007004),(0x302b010001005,0x15007004),(0x30a1002001005,0x15007004)]) (
  TL [(0x30c00ce002001,0x15007004),(0x400308e002001,0x150cf007),(0x308e074002001,0x15007004),(0x400308e002001,0xd0015007),(0x1800308e002001,0x15007004),(0x2c00308e002001,0x15007004),(0x400308e002001,0x150070b9),(0x400308e002001,0x5e015007)])) (
  TL [(0x401d003010001,86023),(0x22003010002001,0x15007004),(0x302b010002001,0x15007004018),(0x302b010002001,0x1500700402c),(0x302b010002001,0x700402c),(0x30100b1002001,0x15007004),(0x40030b1002001,86023),(0x4003010002001,0x15007041)])) (TN (TN (
  TL [(0x30a6010002001,0x15007004),(0x7a003010002001,0x15007004),(0x30100a7002001,0x15007004),(0x3010011002001,0x1500707b),(0x4003010002001,360455),(0x30100a8002001,0x15007004),(0x30100a9002001,0x15007004),(0xaa010011002001,0x15007004)]) (
  TL [(0xe02c003002001,385031),(0x2c003085002001,28676),(0x402c085002001,7),(0x40d5003002001,86023),(0x4086003002001,86023),(0xe004085002001,86023),(0x40d5085002001,86023),(0x4086085002001,86023)])) (
  TL [(0x4a003002095001,86023),(0x40c4003002001,86023),(0x4049003002001,430087),(0x400300a002001,0x15067007),(0x700400300a002,86119),(0x4a003002006001,86023),(0x4049003002001,434183),(0x406b003002001,86023)]))) (TN (TN (TN (
  TL [(0x6c010011002001,0x15007004),(0x406c011002001,86023),(0x3010011002001,0x15067007004),(0x6c003010002001,0x1506e007004),(0x3010017002001,0x15067007004),(0x6c003010002001,0x70015007004),(0x30a1010002001,0x15007004),(0x49003010002001,0x15007004)]) (
  TL [(0x42004003002001,86023),(0x1c00302b002001,0x6a007004),(0x401c003002001,434183),(0x1d00302b002001,0x6a007004),(0xe00402b002001,434183),(0x7a00302b002001,28676),(0x4071003002001,86023),(0xe0040a6002001,86023)])) (
  TL [(0xf004003002001,585735),(0x4003002095001,585735),(0x400c003002001,585735),(0x4003002006001,585735),(0xd004003002001,585735),(0x4003072002001,585735),(0xe004003002001,585735),(0x40030bd002001,86023)])) (TN (TN (
  TL [(0x404f010002001,86023),(0x50003010002001,0x15007004),(0x50003010002001,86023),(0x30ad010002001,0x15007004),(0x30ae010002001,0x15007004),(0x3010052002001,0x15007004),(0x4003052002001,86023),(0x402b010002001,0x1500700e)]) (
  TL [(0x61004003002001,86023),(0x1800302b002001,28716),(0x400302b002001,0x15007042),(0x2c00302b002001,0x7042004),(0x400302b002001,28738),(0x40030dd002001,86023),(0x40030de002001,0x15007042),(0x40030df002001,86023)])) (
  TL [(0x4003002095001,86103),(0x400c003002001,86103),(0xe004003002001,86103),(0x400302b002001,87),(0x40030c9002001,86023),(0x70040030c9001,21),(0x94003002001038,86023),(0x400305b002001,86023)])))) (TN (TN (TN (TN (
  TL [(0x19003002001005,0x15007004),(0x2b02a002001005,0x15007004),(0x6400302b002001,0x15007004),(0x4064003002001,86023),(0x1c003002001005,0x15007004),(0x302b002001005,0x15007004018),(0x302b002001005,0x700402c),(0x48004003002001,86023)]) (
  TL [(0x401d003002001,86023),(0x406d003002001,86023),(0xe0040a4002001,86023),(0x40a5003002001,385031),(0x400c085002001,86023),(0x40d3003002001,86023),(0x302a00a002001,0x15007004),(0x302b00a002001,0x15007004)])) (
  TL [(0x400302e002001,0x15067007),(0x400302e002001,0x68015007),(0x400302e002001,0x15069007),(0x700400302e001,86121),(0x400302e002001,0x6a015007),(0x700400302e001,434197),(0x400302e002001,0x150b7007),(0x400302e002001,0xb8015007)])) (TN (TN (
  TL [(0x18003011002001,0x15007004),(0x7c003010002001,86023),(0x304c010002001,0x15007004),(0x404c010002001,86023),(0x7e003010002001,0x15007004),(0x7e003010002001,28676),(0x30100ab002001,0x15007004),(0x3010017002001,0x150070ac)]) (
  TL [(0x2c02b02a002001,28676),(0x400302a002001,0x15007042),(0x40030d9002001,86023),(0x1d01c003002001,0x15007004),(0x4900302b002001,0x700401c),(0x1c00302b002001,0x700402c),(0x1c003002089001,0x15007004),(0x2201c003002001,0x15007004)])) (
  TL [(0x4049003002001,479239),(0x406c085002001,86023),(0x4076003002001,86023),(0x4093020002001,86023),(0x4003020002001,0x150c7007),(0x3020002001038,0x15007018),(0xf003020002001,86023),(0x4003020002001,0x15069007)]))) (TN (TN (TN (
  TL [(0x3010002001038,0x15007004018),(0x3010002001038,0x15007018),(0x3010017002001,0x1500700f),(0x30a2010002001,0x15007004),(0xa3003010002001,0x15007004),(0x400c003010001,0x15069007),(0x400c003010001,0x6a015007),(0xc010011002001,0x15007004)]) (
  TL [(0x401c02b002001,0x1500700e),(0x14004003002001,385045),(0x401d02b002001,0x1500700e),(0x1800302b002001,385028),(0xe02c02b002001,86023),(0xe02c02b002001,7),(0x5f00402b002001,86023),(0x5f00402b002001,21)])) (
  TL [(0x4003002001043,0x15007014),(0x4003002001043,0x15007081),(0xc3004003002001,86023),(0x8c003002001043,86023),(0x406c0a1002001,86023),(0x4019003002001,86023),(0x4049003002001,421895),(0x4003020002001,0x15067007)])) (TN (
  TL [(0x1900302a010002,0x15007004),(0x4019003010002,86023),(0x1a003010002001,0x15007004),(0x1a00302a010001,0x15007004),(0x401a003010001,86023),(0xaf003010002001,0x15007004),(0x2b02a010002001,0x15007004),(0x302a010002001,0x1500700402c)]) (
  TL [(0x1c003002001038,0x15007004),(0x4003002001038,0x15007014),(0x18003002001038,0x15007014),(0x14003002001038,86023),(0x18003002001038,0x15007081),(0x18003002001038,385045),(0x3085002001038,0x15007004),(0x4085002001038,86023)]))))) (TN (TN (TN (TN (TN (
  TL [(0x49003002001005,0x15007004),(0x49003002001005,28676),(0x30a2002001005,0x15007004),(0x302b002001005,0x5e007004),(0x4085002001005,86023),(0x8c003002001005,86023),(0x6300302a002001,0x15007004),(0x4063003002001,86023)]) (
  TL [(0x4003002095001,0x15007014),(0x40d1003002001,86023),(0x18003002095001,0x5e015004),(0x30020d200109b,0x15007004),(0x8c003002095001,86023),(0x400c0a4002001,86023),(0x401a003002001,86023),(0x400c0a6002001,86023)])) (
  TL [(0x4003010002001,0x15007042),(0x42004003010001,86023),(0x4003010002001,0x150070b2),(0x30100b3002001,0x15007004),(0xb400302e002001,86023),(0x400302e002001,0x150b5007),(0x400302e002001,0xb6015007),(0x406c02e002001,86023)])) (TN (TN (
  TL [(0x40aa011002001,86023),(0x3017011002001,0x15007004),(0x3046011002001,0x15007004),(0x72010011002001,0x15007004),(0x2a010011002001,0x15007004),(0x2b010011002001,0x15007004),(0x3010011002001,0x1500700402c),(0x3010011002001,0x15007004)]) (
  TL [(0xd6004085002001,86023),(0xd7004003002001,86023),(0xd708c003002001,86023),(0x9d004003002001,86023),(0x1a019003002001,0x15007004),(0x19003002087001,0x15007004),(0x302a0020010d8,0x15007004),(0x1802b02a002001,86020)])) (
  TL [(0x40c5003002001,86023),(0x1c049003002001,0x15007004),(0x4a003072002001,86023),(0x4049003002001,385031),(0x1c049003002001,28676),(0x490030020c6001,28676),(0x73049003002001,28676),(0x4a003045002001,86023)]))) (TN (TN (TN (
  TL [(0x49003010002001,28676),(0x3072010002001,0x15067007004),(0x6c003010002001,0x5e015007004),(0x3010020002001,0x15007004),(0x4003010002001,86103),(0x3011002001038,0x15007004),(0x2a010002001038,0x15007004003),(0x2b010002001038,0x15007004003)]) (
  TL [(0xe07a003002001,86023),(0x4055003002001,86023),(0x4082003002001,86023),(0x4083003002001,86023),(0x4084003002001,86023),(0x40030ae002001,385031),(0x400305d002001,86023),(0x1800300200109b,86023)])) (
  TL [(0x70040030bd001,21),(0x40030be002001,86023),(0x70040030be001,21),(0x4a003002001043,86023),(0x40030bf002001,86023),(0x30c0002001043,0x15007004),(0x40030c1002001,86023),(0x40c2003002001,86023)])) (TN (
  TL [(0x302b010002001,0x5e007004),(0x2c003010002001,0x5e007004),(0x3085010002001,0x15007004),(0x4085010002001,86023),(0x8c003010002001,0x15007004),(0x8c003010002001,86023),(0x302a010002001,0x15007004019),(0x19003010002001,0x15007004)]) (
  TL [(0x308e002001038,0x15007004),(0x3002095001038,0x15007018),(0x40030ca002001,86023),(0x30c0002001038,0x15007004),(0x4077003002001,86023),(0x1a003002001038,0x15007004),(0x302a002001038,86040),(0x4078003002001,86023)])))) (TN (TN (TN (TN (
  TL [(0x301002e002001,0x15007004),(0x4003010002001,585735),(0x6c003010002001,0x15067007004),(0x406c003010002,0x15067007),(0x6c003010002001,0x68015007004),(0x406c003010002,0x68015007),(0x6c003010002001,0x15069007004),(0x6c003010002001,0x6a015007004)]) (
  TL [(0x1800300a002001,0x15007004),(0x400300a002001,0x5e015007),(0x19003002006001,0x15007004),(0x40d4003002001,86023),(0x1c003002006001,0x15007004),(0x4003002006001,0x15007014),(0x4085002006001,86023),(0x18003002001079,86023)])) (
  TL [(0x1800302e002001,0x15007004),(0x2c00302e002001,0x15007004),(0x400302e002001,0x150070b9),(0x400302e002001,0x5e015007),(0x40030ba002001,86023),(0x40bb003002001,585735),(0xbc004003002001,585735),(0x406c003002001,585735)])) (TN (TN (
  TL [(0x72010017002001,0x15007003),(0x2b010017002001,0x15007004003),(0x3010017002001,0x15007018),(0x3010017002001,0x1500702c),(0x3010017002001,0x15007004),(0x18003017002001,86023),(0x4051010002001,86023),(0x304f010002001,0x15007004)]) (
  TL [(0x1c0da003002001,0x15007004),(0x40030db002001,0x15007014),(0x400302b002001,0x15007014),(0x2c01c003002001,0x15007004),(0x302b0020010dc,0x15007004),(0x1d00302b002001,0x700402c),(0x400309e002001,0x15007081),(0x400302b002001,0x15007081)])) (
  TL [(0x7004003020001,86121),(0x302a020002001,0x15007004),(0x302b020002001,0x15007004),(0x18003020002001,0x15007004),(0x18003020002001,86023),(0x4003020002001,0x5e015007),(0x40c8003002001,86103),(0x18093002001038,86023)]))) (TN (TN (TN (
  TL [(0x400c011002001,86023),(0x400302e002001,86023),(0x30a4010002001,0x15007004),(0xa5003010002001,0x15007004),(0x4003010002079,86023),(0x3010017002001,0x1500700d),(0x4003020002001,86023),(0x302b010002001,0x6a007004)]) (
  TL [(0xe00402b002001,385031),(0x1c00302b002001,0x5e007004),(0x401c003002001,385031),(0x1d00302b002001,0x5e007004),(0x401d003002001,385031),(0x8c00302b002001,7),(0x41004003002001,385031),(0x42004003002001,385031)])) (
  TL [(0x406c003002001,86103),(0x4a003002001038,86023),(0x406c0a2002001,86023),(0x4049003002001,425991),(0x401c003002001,86023),(0x400308e002001,0x15067007),(0x700400308e002,86119),(0x4a003002095001,0x15007004)])) (TN (
  TL [(0x30100b0002001,0x15007004),(0x40030b0002001,86023),(0x302b010002001,0x1500700401c),(0x1c003010002001,0x15007004),(0x1c00302b010002,0x15007004),(0x401c003010002,86023),(0x1d003010002001,0x15007004),(0x1d00302b010001,0x15007004)]) (
  TL [(0x400308e002001,0x68015007),(0x700400308e002,426005),(0x40cb003002001,86023),(0x40cc003002001,86023),(0xe0040a2002001,86023),(0xe0a3003002001,86023),(0xcd004003002001,86023),(0x308e096002001,0x15007004)])))))
noncomputable def s29_st8 (i : Nat) : List Nat := getW swAt (s29_stT8.get (0,0) i)
noncomputable def s29_hT8 : BTree (List Nat) := TN (TN (TN (TN (TN (TN (
  TL [[0x7006005003004,20482321],[0x1001009008003005,7],[0xc00d005003004,61442321],[0x100f001005003004,73744,0xfcc124138b886,0xea6634403f384a,61450513],[0x100f013003001005,16,0xfd672c138ba09,0xfda34403f60d0,0xea7235c3a9b8d4,61462744],[0x1004003001012005,86031,0xea7a80803ea1c2,0xea7e82003ea1c8,0xea7223803f608d,61460624],[0x1004003001012005,65557,0xea8280803ea9c2,0xea8682003ea9c8,0xea7623803f688d,4169873],[0x1014003018001005,0x400a006019012]]) (
  TL [[0x100100f01f004013,0x1c01901d01b00c,0x4ed280c03eb003,0xecf083c03eb00f,0x121636003f98d1],[0x103e03800101b014,0x5001900a007,0xecf245c0486017,62118171],[0x100100501103a01b,0x43031004019,0x4f4681803f9806,0xfe60543b3ea10,20804117],[0x105100d00101b011,0x105001900a00c016,64,0x4f5c44003f9810,4493336],[0x100c00801900502a,0x105a00104001401b,0x400a00700601f,0xfd670c3b3f983,0xecde2103b40a03,0x121863803eb08e,0x4f5e83803f59ce,0x10302403b3a88f,0xed0676c00089d8],[0x101600801900501b,0x101f05700102a011,67137548,0x4f6080c040b003,4239758],[0x101400501101b040,0x100c01601f001012,67211270],[0x100100501b014011,0x100600700c01601f,327705,0xed0a44403f9811,0xfac2603b41896,62142744]])) (
  TL [[0x105400304402e015,0x45055050,0xfb40203aeb886,0xfb40280403809,0xfb403c3af508a,0xfb40440403810,0xfb404c0403812,61872532],[0x2a02b02c02e015,0xfb403c3aec90d,0xfb434403f30d0,0xfb435813a7111,0xec3c45c3b0d916,4209051],[0x101f01902a00c007,0x2c02d02b,0xec328103b0d202,0x102682c0403a09,0xfb884403fd20f,0x10ba86c0443a16,0xec3e4883b0691c,4407843],[0x100a01f019007016,42,0xfb48240414a02,4117007],[0x101f02a007016005,102463,0x104c72004149c2,0xec468283b1098a,0x101273403ff08d,0xfac23c041c88e,0x4e7c85c0423890,0xec3e36c3b078d8],[0x100f00100300502a,0x2b01f03f],[0x100f01200800501f,0x1600a00300102a],[0x104a034001005016,0x100402e00701f01b,61483,0x4ea043803ed00e,0x4ea244403ed011]])) (TN (TN (
  TL [[0x100301601001502e,0x101b00a00c031001,0x2c02700f02b005,0xeb5e8203ac1982,0x100e0441393a0d],[0x100301f015010016,0x100a00c01d01c001,0xf02b00402e031,0xfb403c03eb08e,0xeb7225403ed011,129241],[0x101b01f001003005,0x101901002e00f02b,28],[0x100801b00502e02a,114710,0x100c35004039d0],[0x102c011016010012,0x1c03f01f02b,0x100e51c3ab7942,0x100e030040380b,0xeb78248040380f],[0x101f01900100302b,0x101002a00501b00c,188460,4153472],[0x100501900100302e,0x103102d00f02b02a,114695,0xfe663003f6880,0xffc26803f9814],[83972138,0xfb40540403814,0x100e35c3ade916,0xfb43603adf917,61737240]]) (
  TL [[0xc01901b016,0x4fe644813f910e,62241043],[0x1f00a007019016,0x4fde62003ff140,0xed5845013f9210],[0x1f01900a007016,0x4fe850413a2140,0x4fe061813fa945,0x4fee23813fb18a,62222606],[0x101901600f00d006,0x200501f001050,0x4e8c70003eb140,0xfa401c13a3186,0xfa40201392987,0x4ff024403e900f],[0x1046014019015011,0x501f00305001b,0x4f0060413a3980,0xfa803c1392982],[0xc01101e019016,0x4fe444413fc910,0x4e6e44c13fd112],[0x101901600f00d006,0x38011050,0x4e9070003ff140,0xfca01c13a4186,0xfca0201392987,0x4fe824403f280f,0x4ff62483b20911,20947091],[0x101404601b019011,0x1603804700f050,0xec0a60003ff140,0xfca00813a4181,0xffc00c1392982,0x4f8c24803f280f,20949139]])) (
  TL [[0xa01f01b014,0xfd650c3b1d980,0xec7c82013bb1c8],[0x105b01d00e006004,0x1f01b00f,4208960],[0x101b01d012004007,0x1f038005,61544768],[0x100100503801f014,0x100a00705300301b,69681,0x4eee41003ea002,0xfa805003ea00f,61995287],[0x101f038014,0x4eee22003ea006],[0xa00603101f014,61995392],[0x100e01600d007004,0x105c00501b00a010,31,61548864],[0x105c01600e00d004,0x3101c010,61552960]]))) (TN (TN (TN (
  TL [[0x100400501b00302a,28,0x1020714138b900,0x102835003f21c6,0xead236004038d7,61561112],[0x101900401b00502a,28,0xeada44413920d0],[0x2e01b00f014013,0x102080c03f5900,0x102e8543ab8211,0xeae247c040c917],[0x401501b00f014,0xeae6460040d112,0xeaee4743aba91c,0xeaf648c3abc91f],[0x3800f01401f037,0x103681003ea100,0xeafa47c040e216],[0x401501c010011,0xeafe464040e913,0xeb064743ac091c,0xeb104883ac2920],[0x100101500300502e,0x100701f019013014,0x1002200a,0xeab680803ed182,0x4e4a8340407183,0x4e4c4400403810],[0x100300402a007005,0x100201b00101f015,0x2b01602700d03a,0xeabe60c3a99900,0xeac280c03f31c3,0xeaca6303aae986,0xfcc7383ab488d,0xeafc2441393a0e,0x1e75c3ac0991,0xeb1666c3ac509b]]) (
  TL [[0x1011015008007016,0x106306201b019003,12],[0x103100e00401c016,0x100c00a005010007,13,0xfcc61c03f31c0,0xfaa26003f3189,62171416],[0x101c01601000e00d,0x5d005029,0xeb6e7003ada940,0x104c03c03f3147,0xea624443b4b891],[0x101b010007031004,0x101601c05c00a040,12,0xfcc6040409980,0xfce21803f3183],[0x105c01c038004016,49248,0x4f9844813e5911],[0x101d03101c00a016,84287519,0x4f968403adc940],[0x101901601000e00d,0x200501f03c029,0x4f746183ac1940,0x4e4e61c03f3147,0x4f9a244040480f],[0x106001b019004016,12,20871442]])) (
  TL [[0x101f011016003005,0x1200c00f],[0x100a04001b005011,31,0x4ebe8203b17980],[0x105300c015011005,127047],[0xa04001f005011,20644224],[0x1039015016011005,339980],[0xc01f01101c005],[0x100c01101f016005,83,61966611],[0x101f01900300c005,0x1601b00f]])) (TN (TN (
  TL [[0x1015011012016010,0x5103f02c02e,0x4e4e72c3af6942,0xebc423803ed00c,20568334],[0x100301f015010016,0x100c02a01c011001,0x2b00402e03100a,0xfb404403ed00f,0x1e75c03ed093,129049],[0x103f012011016010,0x1c01f01502c,0x100e02c3ac2942,0xebc823803ed00c,0xfb413c139e10e],[0x100100300501502b,0x101000c01b01f02e,42,0xebde80803ed002,0x4e648343af8a08,4116495],[0x100500701f01502e,0x2a00f02b001003,0xebe680803ed002,0x4e688343afaa08,0xfb404403ed00f,4209051],[0x101300500100302a,0x1000f02b004,0x100e05003ed0d1,0x10a23600428815,0x10a236804038d9],[0x100c01600400502a,0xa007006,0x100e5243acd944,0x10a2038040380d,0xebf23483afb8d1,0x100e1503afd8d3],[0x101b01f019005016,188465,0xebfc80804149c2,0x101473404131c8,0xebee43c042880f,0x10ba35c0428811,0xff6364139f118,20580633]]) (
  TL [[0x103101f01900c007,393249,0x110e50003e9840,0x50126201403983,0xed8e4443b5c90d],[0x100a01f00c017007,11,0xec3e5003aaa840,0xed8e8303b64989,62249233],[0x100a015005016007,33656840],[0xa019005016007],[0x106201b01d007016,0xa06305c00501f,0xec466003b10940,0x4fba83c0414941,0xed9234c3b5e8d1],[0x100f00501f008003,0x1201603f01002a],[0x100700801b015016,17],[0x100f00500802a003,0x1201602c03f010]])) (
  TL [[0xa04001b005014,0x4f208203b30980],[0x1007046015014005,110641,20562193],[0x701401e016005,0xecca4483b3190e,20560147],[0x3101b00a007005,0xecce5043acf940,0xecd65143b34981,62069196],[0x101b01f003007005,16,0x4f2634813c9091],[0x101b01f007005003,16,0x4e6e33013bf08b],[0x1f01201700500f,62032321],[0x101901f00802a005,0xa031006037,0x1052514045b144,0xfa653803e914d,0x116c5503b368d2]])))) (TN (TN (TN (TN (
  TL [[0x100c006025018005,0x100401500102600e,73731,61471239],[0x100502300c007012,0x1000f00a017,0xeaa080c3aa6a02,0xff426803fd099],[0x1004023007027005,0x101f01600a012002,12,0xfaa60403ea980,0xfcc66c03e989a],[0x1023012027005004,0xc01f00d016010,0xfaa5083aa0980,0xfa603c3aa80cd,0xeaa414803ec050,0xea8e6503aa9893],[0x100702801a010005,0x101500102900d00e,18,61479431],[0x1007016004017005,0x1000f02300a,0xeaa28103aa9202,0xff447003e9a16,61516066],[0x1007012017016005,4,0xeaa680803e99c2,0xff43603aaba04,61515995],[0x1010012008005016,0xc019001,0xeaae23803fd04d,61522128]]) (
  TL [[0x1011019015007004,0x4705f005003031,0x4e4e6083ad7980],[0x102600f01900e006,84013118,0x4ede6183aba940,0x4e4a61c03f3947,0x100a03c13de1cc,0xed1644413de891],[0x101c01e01b004019,28687,0x4f786040403940,20560147],[0x101f02101b011007,290821,0x4f7c6080409940,20562195],[0x101401b01f019011,0x104600f020050021,0x600c047,0x4e8c60403ff140],[0x101402101f01b011,0x47003020046,0xfca00803ff140,20840834],[0x100401400502201f,0x100a007002019001,229393,0xed1a80803ea002,0x4f8883403ea18d],[0x103103801f027005,0x100c002019001004,0x16014007,0xed1e80803ea802,0x4f8a83403ea98d]])) (
  TL [[0x101001300400f003,0x100600c00501f01b,0x1201900a007,0xec4e45c03f5817],[0x101300400f010003,0x100c00501b007016,0x1201900a],[0x101200301501300f,0x105300c00801f004,0x5001900a007,4151319],[0x301b01200f,0x4eac22003f5807],[0x1012003015013010,0x101c00c004007016,327705,20625680],[0x101501b016012010,114691,20627593],[0x103801b00301200f,0x5001900a007015,4151319],[0x101b003016012010,0x5001900a00c011]])) (TN (TN (
  TL [[0x100800501b02a019,0xa00700600b004,0xeb4221003f5983,0xfb873803f5989,20544014],[0x101f01500402a005,0x51031038,0xfb45143abe144,0xeb8642c3ade88b,0xfb4038040380d,0x102655003ed054],[0x100301900f01502e,0x1007038013014001,0x2d01002200500a,0xeae660c3aba982,0x4e4a8381392a0d,0x4e604400403810,0x2476004039d6],[0x102e01501401200f,0x1903803f02d,0xfb450c3aee942,0xfb403013929cb,0xeb8c4343ae008d,4208975],[0x100402a007015005,0x102c01b00100301f,0xf02b027,0xfb461803ed183,0xfb473803ed00d,0xfb40441393a0e,0xfb426c1393a11,4233627],[0x100701500402a005,31,0xeaf451403ed143,0xeb8e42c3ae088b,0x4e4e73003ed00c,0xfb414c040380e,4233555],[0x100700100301f016,0x1b00f02b00402e,0xfac26003eb1c7,4167897],[0x1502a005,0xfb40540403814,0x100e3643aef916,0xfb43683af0919,61806874]]) (
  TL [[0xa01900c017007,0xec1e50003fd040,0x50088303b5e988,62249236],[0x100800501601501b,0x100201900a00700c,24607,0xfb46043b08980,0x500481c0403184,0xed7c45c3b5e915],[0x100f00500402a003,0x1201603f02d010],[0x103100d004019005,0x705c027050015,0xfcc7000413180,0xfcc60c3b09a00,0xfcc6300413086,0xfaa24804131cf,0x4e4e84803f3012,0xfcc05403f3014,0xfcc06003f3017,0xfcc66c041309a],[0x1f00401a005007,0xfcc61c03f31c0,0xfcc62803f3189],[0x101a01d019005007,10,0x104c61c04149c0,0x10526280404989,20886036],[0x1050004007005029,0x100d00e02801a019,32785,0xec2a80403fa181,0x105274c0402086,0xfcc05c03e98d6,0xfcc66c03f3018],[0x103100d03c02e029,26,0x104421803f31c0,0xfcc03803f318c,0xfb404c04111cf,0xfcc05403f3014,0xfcc0581393915,0xfcc05c3b5f916,0xfcc0603b61117,4141467]])) (
  TL [[0x100e02101201b007,0x2000400501f,0x4ef661c3acc940,0xec9c4403b2090e,20705555],[0x101601f00f00d006,0x1011050021020019,5,0x4f0061803ff140,61999377],[0x100f01f01600d006,0x2100101b020,0xfcc01c3ace940,20711815],[0x101000f01f01d003,0x1201603100502a,62027986],[0x101000801f00300f,0x1200a00700501b,61974807],[0x501201f00f,0xec6a8103b27a03],[0x100f00500800302a,0x12016010,0xfac13803eb04d,62032082],[0x103700301f01500f,0x100100401b008012,0xa00705300c,0x4e6c45c03e9014]]))) (TN (TN (TN (
  TL [[0x100302a01500501f,45,61684235],[0x102d02a01f00500f,18,0xeb4080c04039c1,0xeb568283ad49ca,0xeb4234804159cf,0x104e05003ee9d3,4276375],[0x103801f00300502a,90161,0x100e364040d9c5,4116698],[0x102c01500300502e,0x1031019013011001,0xf02b01b00a00c,0xeac28083aaf982,0x4e4e8340409183,0x4e3540409811,45526],[0x1015001003005016,0x100c01f03701c011,0x2b00402e03100a,0xfb404403ed00f,0x7e36400079d7],[83947541,61696276],[0x101c01b005010015,282692,61700373],[0x101300500102a015,27,0x100e35c04030d4,4116696]]) (
  TL [[0x1031038005019016,0x1a01b01f050004,0x104c61c04149c0,0x4fac4600405188,20887833],[0x3100c00f009016,0x121c1183afe9c0,0x10100300487008,0xed4a2483b5188d],[0x101b05c038031019,0x201f004005,0x104c6040413180,0x4fb24600405182,20893977],[0x100702101f031016,0x1b00a00c,0xed506040434140,0xed546183b51983],[0xc01701901b016,20898066],[0x1f01901701b016,0x4fac504139f140,0x4fba61813ec945,0xed5a4383b558ce],[0x1901701603800c,0xed5644403fd940,20916756],[0x3101901700c016,0x4fae50413a0940,0xece821013f3143,0x4fce51c13ed145,0xed5e52813e6188,0xed5a43413ee0cd,20922766]])) (
  TL [[0x100c00902500f005,0x12015004,0xfd671c03f59c1],[0x100f00c003008015,0x105b01f014059005,0x1001b019,0x4eb88103b14a01],[0x101b012019005016,0xc003001010],[0xa01b01001600f,0x4edc80c3b159c1],[0x101801900e006005,0x1f014050,0x4ede6180407140,20676881],[0x100c01f00e006005,155672,0xeab670003ed140,0x4e4a61c03ed147],[0x401f018005007,0x4ee04383aac940,61970707],[0x101f03700500300f,0x100600c01b010008,0x1200a007,0xec6a45c03ec094]])) (TN (
  TL [[0x100c02202602e02b,217149,0xec0e80403f3801,0xfb461c03f38c3],[0x102e02b03002602f,0x5000103503d,0xfb45083b048c2,0xfb401c3ae8886,0xeba422403ed008,0xfb403c03ed00a,0xfb404c03ed011],[0x101900c003022015,0x100501b05301f050,16,0xfb43581392a0e,4116696],[0x105200502e01502b,84,0xec0e804043d801],[0x105402e02b052015,327683,0x100e0201396886,0x101a02813a5889,0x101a044040380f,4220947],[0x2a02d02b02e015,0xfa233c139610d,0xfa234413a6110,0xec1645803ed0d6,0xec1846003ed0d8],[0x101701f01203f02e,0x1602c02d00700c,0x10260400441886,0xec1a2640409811,61896858],[0x101f01900700c016,43,0x101a82403ed202,0xfa283c3b08a0b,0xec1e4740403211,61899041]]) (
  TL [[0x100701a012010005,0x1500800d,0x105271c04149c1],[0x100902500f012005,0x1500801f00c,0xeb4e71c3b2b9c1],[0x100900501201f00f,45122,0xecd08083b2c9c1,0x10566383ad49c7,4123023],[0x2501200500f,0xecd48083b2d9c1,0xece212c3ad59c6,0x105653003ea04c,4104207],[0x100b03100504801f,15,0x4f1880403e91c1,0x105661c3b36202,0xfba6280415989],[0x102101201f03100f,6,0xecc88083b2e9c1,62101777],[0x100301001901600f,0x100700600c020005,0x3101f01500800a,0x4f3e80803ff1c1],[0x1900a01001600f,0x4f407083b2f9c1,0xffc52c13d0a02,62101778]]))))) (TN (TN (TN (TN (TN (
  TL [[0x101200d001005004,0x3007017002,61446663],[0x7017002005004,0xea6280c3aa29c3,0xea6a8181388a05,4141075],[0x100300a01a001005,0x4019012010011],[0x101f012007016010,0x1100500c021020,0xea8e80803f31c2,20504858],[0x100601101001600f,10,0xea94808138f1c2,20511235],[0x101f01101601000f,40966,0xea9880c1390202,20504721],[0x1004006023022005,0x100701f01200c002,147466,0xfa860403ea180],[0x100f012022004005,0x100a00701f023006,36,0xfa85083a9e980,0xfa403c3aa68ce,0xea9c24803f3011,4182035]]) (
  TL [[0x101400c001025061,0x101903100901f005,0x1101b008,0xed028003b3f980,0xfd67283b38883,0xfd604c13d7a0a,0x121c76c03f5816],[0x101b02700c007004,0x5f00301d01f,0xfcc50803eb842,0x4f6a21413da182,20820428],[0x104000f03101b014,0x1900a00701600c,0x121c60c3b41980,20689417],[0x100800100300f004,0x100500a00700600c,16,62149121],[0x101601f01401b011,6,0xfac50c3b43980,20742664],[0x101401b019004015,0x1d01c00f05001f,20674945],[0x101401901500c004,0x501f00301b,0x4e4a6083ad6980],[0x101101b019004015,0x105c01601d010050,0x4703100c,20828545]])) (
  TL [[0x1007057003016015,0x102b00402e01f01b,15,0x4e6c444139b10e,0xec4435c3b10895],[0x55003015016,0x4e6621c3aed846,0x4ea42283aee049,0xec462383b0884d,61939920],[0x102b02c02e016015,42,0x4e6843804030cd,0x4ea644404030d0,0xec4c4643b12913],[0x100502c00100302a,0x3f00f02b],[0x100f01d019005003,0x101603902a01001b,18,4139085],[0x100501900400f003,0x100a00701301f010,18,4151319],[0x101900400f010003,0x101300a00c005016,18],[0x100f00500400302a,0x12016010,0xfca03803f284d]])) (TN (TN (
  TL [[0x102e01500400502a,27,0xfb4514040b944,0xfca538040394d,0x4e583403ae190f,0xeb8e4443ae2910,0x102655003ed054],[0x101b01901f00502a,0x1031038004008013,114710,0xeb9245803eb0d4,0xeb9636004038d7,0xeb9a36804038d9],[0x102d02a01900500c,0x100401401304f00f,0x4e01c01b03901f,0x102860c3a9b880,0x100c61c040c985,0x100c6240403188,0x100c03c040318b,0xfe63440403010,0xfac34c0403012,0x100c3580403195,0xeb9e45c00260d7,0x100c26404098d8,4206811],[0x102e01b01500502a,114713,0xeb9244c03eb013,4206804],[0x101b01902d01502e,28,0xfb460c3a9c880,0x4e5a8243ae8a03,0x100e04c1396212,0xeb9e4500403814,4208793],[0x101602c01901502e,27,0xeba660c3a9d880,0x10302183aeaa03,0x10266303aeba09,0xebb28483adda0f,0x10260503ae58d3,0x10722680409815,4233627],[0x2a01b01602e,0xffc4503aeda0b,0xeb9a45c0403216,4311325],[0x101b00100302e02a,0x101000f02b013005,0x1c004015,4206804]]) (
  TL [[0xc01101e019016,0x4fec44413fe110,0x4e6e44c13fd112],[0x1003014011015016,0xb04800601f019,20746382],[0x101b01401f011016,49224,20746382],[0x100200601e01b016,0x2000101f,0xed644403b5890e,62241041],[0x101901500400500c,0x102205001b01f006,339988,0xfce700043d980,0xfb460c3b03a00,0xfb464803ea092,20523538],[0x100401400c005026,0x102501f018019050,0x800e01b006,0xec1280403ed001,0xfb406003e90d6],[0x100c004012003005,0x100a006017002022,86051],[0x101900a01700c007,8241,0xec1a50003fd040,0xed764503b5ca0f]])) (
  TL [[0x104601b019014015,0x100501f01c00203e,10,0x4e4a60813b7981,4112399],[0x101600400d005007,31,0xfcc62003f31c0,4141449],[0x100f02501f00501b,8198,61622592],[0x100d01b016010007,0x2100400501f,0x4ef661c3ac5940,0x4efc44c3b2090e],[0x100402801a007005,126990,0xeb1e7003ac6940,0xec8661c03f3147,0x4e4e62003f3008,0xfb204c03f300a],[0x100500201d007004,23,0xec8e8003b22980,62016010],[0x103101d01b007004,0x1f00505c,0xfcc5083ac8940,0xfce10c3b21982,0x4e4e60c03f3143,0x4ef674403f3045,4110355],[127003,0xeb2e50003e9040,0x4efe6183b25981,62024207]]))) (TN (TN (TN (
  TL [[0x1f00700402a005,0xeb1a50c3a9a900,0xeab25143ac79c3,0xeac65283ac8948,0xeada42c3ab588b,0xeb2a5303ac984c,0xeae413813939cc,0xeb3014c3abb94e,61655379],[0x103d01f01d01b005,46,61622559],[0x101b03300f011030,0x400600d01f,0xffc4643ace114,0xeb3a4743ac591c,4108576],[0x101f02a01000f003,0x3100502b,0x100e36403eb0d1],[0x103f02d014005003,0x1201603101b010,0xfb4030040c00b,61667473],[0x100400302a019005,0x1000f01c01b,61671641],[0x100502a003019015,31,0xfb48283ad1a03,4276513],[0x102a003019015005,49,0x10528283ad2a03]]) (
  TL [[0x101901d01f008016,49180,0x4fa244813e590e],[0x101f01901b00c005,151553,0xebde70003ed140,0xfb451c03ea047,20550023],[0x100101b01901500c,0x1f05000301d,0x4e646083af8980],[0x101901601f007005,163841,0xebe670003ed140,0xfb451c03ea847,0xed32650139a187],[0x100101d019007015,0x1b05001c00301f,0x4e686083afa980,62183828],[0x1f01b016007,0xed326040403940,62183814],[0x100f00500402a003,0x100a00700600c010,73750,0x101a038040380d,62187730],[0x100701201700500f,31,0x4ecc70c3b4e9c1,0xed3e7203b17203,0x10565303b50a08]])) (
  TL [[0x101f01900c003005,0x1601b00f],[0x1031019007003005,0x600c058010,0xfae03413b10c9],[0x1031019007003005,16,20648007],[0x100701b01200500f,126986,0x4ecc70c3b139c1,0xfd65303b17203],[0x104004f01b014005,31,20660612],[0x100100c01300400f,0x101f00200301d008,73733,0x4ed28243b18204],[0x101201001301b004,20502,20652418],[0x101f00e00c007005,0x1600101b,0xfb211c0409940,0x4eda61c03f3147]])) (TN (
  TL [[0x101001600703f02c,0x2b00c01f01b005,0xfcc7083aff982,0x100e6203b00a02,0xec0682004099c8,0xfcc734040398d,0x10260381393a0d,0xebf44440409811,0x10d026404038d3,0x4e8646803eb09a],[0x101b01000701f016,0x3f02b00c,0x10a2044042880f,0x100e2483afe111,0x4e8845403ff095,20588825],[0x101602c01500f02e,0x101f020011001003,0x500a00700600c,0x4e8c80803eb182,0x4e8e82003ff183,0x4e4a83403ff189,0x4435003ff18e,0x2075400138d5,0xffc2640016817,4190362],[0x102d02c01101600f,0x1203801002e,0x4e9070803ff142,0xec0a71c03ff147,0x4e4a72c03ff14b,0x4e9424803ff00c,20586643],[0x100100301f00f016,0x100600c01b011015,0x2a00402e00a007,0xfac03c03eb00e,0xfac25403eb013,92185],[0x101f02d01101600f,0x1201b01002c,0xfac51c03eb142,0xfac03003eb00b,0x4e8624403eb00f],[0x1902202b00c,0x10f682403ea100,4117007],[0x100300c050001005,0x103002b02f02e026,0x1b05301f015019,0xfb40103a9f900,0xfb402403ed006,0xfb473803ed00d,0xfb40401392a0e,0xfb40580016892,0xfb406000150d7]]) (
  TL [[0x101101400102a005,0x1003100f01f,0x1052730045b1cb,62093529],[0x103100501704201f,110612,0xecde61c3b36a01,0x4f3083c3b3898a],[0x100103a01100501b,3,20760965],[0x103700100c00800f,0x100501900301d004,73759,0x4f348283b31203],[0x100601201901f005,0x103800203100f025,10,0x4f1261c3ad1940],[0x100f00c003004015,0x103101405b01f005,16,0x4f1280c3b29a01],[0x101901201701f005,110641,0x10505183b2a9c1],[0x101901202801f005,0x10038016031,0x4f1661c3ad2940,20730250]])))) (TN (TN (TN (TN (
  TL [[0x102a01301000f003,0x1b00402b,0x100c35003ed0d1],[0x100f02b011003005,0x1201601f01c02c,0x100e030040380b],[0x100501b014004003,24607,0x101e46c0407118,0xeab247403ed11c,61526303],[0x101b00401403002f,31,0x10222280408087,61528340],[0x100501c011004003,53297,0xeaba4700409119,61536541],[0x101c011004032033,0x30016031,0x102622c03f2087,61540629],[0x1015030001003004,0x601f01b,0xeac6474040381c],[0x1015033001003004,0xd03101c,0xeace4743ab291c]]) (
  TL [[0x100801402a00501f,0x100c00901905a001,0x1601100a007006,0xed2280c03ea003,4104590],[0x1001005014016011,0x100700600c01f01b,56,0x4ec044403ea091,0xed2645403ff095,20556056],[0x100c01f001026005,0x101b006019004014,0x11031025,0xed1a80003ea000,0x4f8882403ea1c9],[0x103102201901f004,0xa038014040,20849026],[0x1007001005028029,0x101600401100d019,0x3801401f031,0xed1e80003ea800,0x4f8a82403ea9c9],[0x100c00900106101f,0x1004019025005014,0x16031008,0xed2280003ea000],[0x100a006016014011,0x1f031019,0xfca5083b49980,20855239],[0x100701201700500f,57,0xed2c70c3ad99c1,0xeb627183a99203,4100428]])) (
  TL [[0x100400f01900502a,0x101200301b00c015,0x1000a00700601f,0xfd672403f5983,0xfac2383b14a09,0x4eb883803f59ce,0x2c76c03f2890],[0x100401900501b016,0x100c010012003015,7],[0x100300401b00f012,0x100600c01601f010,0x501900a007],[0x100301b01001600f,0x101900700600c004,80,0x4eba44403f2891,61954328],[0x101d01f019005003,0x1201601001b00f],[0x1100c00e003005],[0x101101600c003005,15],[0x100e01100d003005,12,61958417]])) (TN (TN (
  TL [[0x100401f01500502a,0x51031038,0xeb9244c03eb013,0xfb436003ed0d7],[0x2e03102a,0xfb48280414a03,0xfac45003ed210,0xeb9645803ed215,0x108e48803ed11b],[0x102d02a00f01f015,331825,0xebca61003ea080,0xebce81004039c4,0x100e7280403987,0xfb463c3af4a0a,0x100e04803f98d1,0x4e6484c03ee9d3,0xfb42580403814,0xfb43680403897,4348379],[0x102c02a01501f016,200760,0x4e6682803ed184,0xff634003ed00f,0x4e6884c3ae68d2,0xfb425803ed015,0xfb43640423898,4360603],[0x101500100300502a,0x103801f01000f02b,90161,0x100e36403eb0d1,4116698],[0x604203101f,0xebd660c0403940,0x4e6c6203ad9986],[0x101500801602a005,233499,0xebbe2303ac3944,0x100e034139890c,0xfb415003ed00e],[0x102c01601001502e,0x1019013011001003,0x501b00a00c051,0xeafe60c3ac1982,0x4e748381393a0d,0x563500403811,0x4e35400079d4,37335]]) (
  TL [[0x1007019031005028,0x1f00d029038,0x105262004149c0,0xfb462403e9889,0xed4c83c041318c],[0x106100c00501b025,0x1c01903100901f,0xfa820c03f59c0,0xfd622003f5987,0xfb862803ea08a,0x101076c03ea016],[0x100500c007025031,0x100906c00401201f,0x38002019,0xfb20043b0c9c0,0xed8c61c3b61a01,0xfb273c03ee18a,0xed4e8481403a0f,62200347],[0x100d008005016007,10,0xfb462004149c0],[0x1010023003007005,0x1017002027004012,86026],[0x106205c005019007,10,0x104c6040413180,0x4fb28500404983],[0x100c01f01b05b015,0x101d031014008019,28,0x10846040403980,0xfb861003e9084,62237202],[0x100501500700c031,0x101405900801f063,0x38002019048,0xed8a6040409980,0x4e6c81c03ee184,0xed528481404a0f]])) (
  TL [[0x301501f01200f,0x4f0a22003e9006],[0x100302201500501f,0x101901200f00802a,0x3801000a007002,0xeca682003ed182,0xecaa46413c4a0d],[0x103801501f031005,0x101200802a003027,0xf00700c002019,0x4e6c8200414982,0x4f1483003e980c,0x2c75813c5a0d],[0x101500f00502a01f,0x1048019008003012,0x1000a00700600c,0x4e6c8243b2b983,45531],[0x104203101200f01f,294935,0x100e5040403940,0xecb660c3b2c943,0x4f1872003e9148,0xfa453003e900b,0xecba7503b2a890],[0x100800301001600f,0x100700600c01f01b,56,0x4f1c44403e9091,0xecbe45403ff095,0x4e6c4603b2e916],[0x1400700e003005,61978897],[0x1f01701200500f,0xec7080c3b279c1]]))) (TN (TN (TN (
  TL [[0x102a01301b004005,114713,20531408],[0x101000f005004003,0x101b00c01301902a,73750,4139085],[0x100100300f01502e,0x100500a00701901f,65570,0xeb5a8203aba982,0x100e0401392a0d,0x100e7581395110],[0x102a01f015007005,0x102b02701b001003,15,0xfb472403ed183,0xfb40343ad7a09,0x4e4e83803ed00e,0x102666c03ed011],[0x100f00500802a003,0x12016010,0xfb4038040380d,61704402],[0x100400500102a015,200735,0x100e36403eb0d0,4116698],[0x100f00501f008003,0x1201603102a010,61708498],[0x101001c00702c016,0x100c031044001005,258066,0xfcc7083ada982,0xeb644183adba02,0xfe623404099c8,0x102603803f31cd,0xeb684440409811,61720730]]) (
  TL [[0xc01f03801b016,0x4fca44813f4911,62228755],[0x1011005031016007,0x1f00d00a,0xed4041803f31c0,0xfcc62403f3187,0x4fd446003ea898,20928794],[0x101b01001600e00d,0x65005038,0xec027003aff940,0xfcc01c3b51105,0xed662441393987,0xed502483b16911],[0x101003103801b007,0x1601f00a,0xfcc6040409980,0x104c21803f3183,0x4fd845c03eb817,20932890],[0x106703801101b047,0x5300705f066,0xec066000403940,0xfcc50803f3842,0xed6c2401393982,62214290],[0x3101b00a00701f,0x4e86500138e040,0x4fdc50c13f5941,0x4f2451c13f6945,20924876],[0x101f00701b010016,12],[0x100701f01b011016,0x5300c063,0x4fe043813f788e,20941072]])) (
  TL [[0x100e014006003005,7,61978897],[0x100701201f00500f,10,0xec708083b1a9c1],[0x101a01900e00d005,0x16028011050,0x4ee46180409140],[0x101a00e00700d005,0x1f00a016004028,0xfcc51c3aae940,20683143],[0x102800e00d007005,0x1a016029019,0xeac27003aaf940,0x4e4e61c03f3147],[0x103d00100501b014,0x101900a00705301f,80,0x4ee8410045b0c3,0xec7225c03f980f,61987095],[0x3d00101b014,0x4ee8220045b047],[0x101f01b025005014,0x100201900a007001,8,0x4eec8243b1c980]])) (TN (
  TL [[0x100503f00100302a,0x2d00f02b004013],[0x100f01200400502a,258093],[0x2a01902702e007,0xeb5441c03ea900,0xfcc83c0413209],[0x1007050015001005,0x103403202e029003,0xd031019033035,0x10523103aa1900,0xeb5031803f30c5,0xfe83243ad6106,0xeba62343ada98c,0x4e4e83803f31ce,0xebcc24403f30d0,0x582483af6111,0xfb4058000b1d3,0x1e75c00158d7,0x540603ac6898,61864347],[0x103400702702902e,53,0xec2680403f3001,0xfcc61803f30c3,0x102623003f3187,0xfcc26004149d3,0xfcc66c041489a],[0x103503402e029032,0x50001033,0xfcc5083b0a8c2,0xebaa2183adb985,0xfcc51c3b0b847,0xfcc1240414848,0xebd0228040980a,0x105203c3aff1cc,0xfcc04403f3010,0xec341483ac7891,0xec026500414813],[0x1019007003027015,0xf02b031050,0xfcc3401393a0e,0xfb4058139b111,4209051],[0x5405500501502e,0xec268040413001,0x10262300413086,0x102666004131d3,0x102666c041309a]]) (
  TL [[0x100100504001b011,0x100c03100303401c,0x50019007,0x4f4641404148c3,0x4f4844003f9810,4493336],[0x103404001c01b011,1,0x4f462240414847],[0x102804701a011005,0x3105f040,4221248],[0x104701b019015011,0x501f00203c05f,0x4e4e60813b9181,4139023],[0x1051011019005016,0xc06001b,20793618],[0x101101f01c005016,49177,20797714],[0x101002100f009016,102401],[0x101900100500802a,0x103801f01101b014,331825,0x1052718045b1c5,0xecea36403eb0d0]])))))
noncomputable def s29_h8 (i : Nat) : List Nat := s29_hT8.get [] i
noncomputable def s29_chk8 (j : Nat) : Bool := stOKF false s29_T s29_t 7 205 s29_st7 (s29_st8 j) (s29_h8 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_0 : sp s29_chk8 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_1 : sp s29_chk8 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_2 : sp s29_chk8 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_3 : sp s29_chk8 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_4 : sp s29_chk8 8 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_5 : sp s29_chk8 8 40 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_6 : sp s29_chk8 8 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_7 : sp s29_chk8 8 56 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_8 : sp s29_chk8 8 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_9 : sp s29_chk8 8 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_10 : sp s29_chk8 8 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_11 : sp s29_chk8 8 88 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_12 : sp s29_chk8 8 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_13 : sp s29_chk8 8 104 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_14 : sp s29_chk8 8 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_15 : sp s29_chk8 8 120 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_16 : sp s29_chk8 8 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_17 : sp s29_chk8 8 136 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_18 : sp s29_chk8 8 144 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_19 : sp s29_chk8 8 152 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_20 : sp s29_chk8 8 160 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_21 : sp s29_chk8 8 168 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_22 : sp s29_chk8 8 176 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_23 : sp s29_chk8 8 184 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_24 : sp s29_chk8 8 192 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_25 : sp s29_chk8 8 200 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_26 : sp s29_chk8 8 208 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_27 : sp s29_chk8 8 216 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_28 : sp s29_chk8 8 224 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_29 : sp s29_chk8 8 232 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_30 : sp s29_chk8 8 240 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_31 : sp s29_chk8 8 248 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_32 : sp s29_chk8 8 256 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_33 : sp s29_chk8 8 264 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_34 : sp s29_chk8 8 272 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_35 : sp s29_chk8 8 280 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_36 : sp s29_chk8 8 288 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_37 : sp s29_chk8 8 296 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_38 : sp s29_chk8 8 304 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_39 : sp s29_chk8 8 312 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_40 : sp s29_chk8 8 320 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_41 : sp s29_chk8 8 328 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_42 : sp s29_chk8 8 336 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_43 : sp s29_chk8 8 344 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C8_44 : sp s29_chk8 8 352 := span_ok (by decide +kernel)
theorem s29_C8 : sp s29_chk8 360 0 := (range_split s29_C8_0 (range_split s29_C8_1 (range_split s29_C8_2 (range_split s29_C8_3 (range_split s29_C8_4 (range_split s29_C8_5 (range_split s29_C8_6 (range_split s29_C8_7 (range_split s29_C8_8 (range_split s29_C8_9 (range_split s29_C8_10 (range_split s29_C8_11 (range_split s29_C8_12 (range_split s29_C8_13 (range_split s29_C8_14 (range_split s29_C8_15 (range_split s29_C8_16 (range_split s29_C8_17 (range_split s29_C8_18 (range_split s29_C8_19 (range_split s29_C8_20 (range_split s29_C8_21 (range_split s29_C8_22 (range_split s29_C8_23 (range_split s29_C8_24 (range_split s29_C8_25 (range_split s29_C8_26 (range_split s29_C8_27 (range_split s29_C8_28 (range_split s29_C8_29 (range_split s29_C8_30 (range_split s29_C8_31 (range_split s29_C8_32 (range_split s29_C8_33 (range_split s29_C8_34 (range_split s29_C8_35 (range_split s29_C8_36 (range_split s29_C8_37 (range_split s29_C8_38 (range_split s29_C8_39 (range_split s29_C8_40 (range_split s29_C8_41 (range_split s29_C8_42 (range_split s29_C8_43 s29_C8_44))))))))))))))))))))))))))))))))))))))))))))
theorem s29_I8 : LevelNF false s29_T 8 360 s29_st8 := levelStepF s29_B s29_W s29_I7 s29_C8
noncomputable def s29_stT9 : BTree (Nat × Nat) := TN (TN (TN (TN (TN (
  TL [(0x9f004003002001,21),(0x7004003002001,160),(0x4003010001005,86023),(0x6c003002001005,0x15007004),(0x4003002001005,0x1500700f),(0x3072002001005,0x15007004),(0x4003002001005,0x1500700e),(0x302a002001005,0x15007004)]) (
  TL [(0x1c00302b002001,0x15007004),(0x401c003002001,86023),(0x1d00302b002001,0x15007004),(0x401d003002001,86023),(0x1800302b002001,0x15007004),(0x2c00302b002001,0x15007004),(0x2c00302b002001,28676),(0x40030020010eb,86023)])) (
  TL [(0x406c003002001,0x5e015007),(0x3020002001038,0x15007004),(0x4003020002001,86023),(0x4093002001038,86023),(0x57004003002001,21),(0x4003002001038,0x150c7007),(0x40030020010e7,86023),(0xf003002001038,86023)])) (TN (
  TL [(0x4003010002001,0xe2015007),(0x302e002001043,0x15007004),(0x400302e002001,86023),(0x40030020010e3,86023),(0xb4003002001043,86023),(0x7004003002001,143),(0x40030020010e4,86023),(0x4003002001043,0x150b5007)]) (
  TL [(0x4003072002001,0x15069007),(0x400c003002001,0x5e015007),(0x400300a002001,86023),(0x302a002006001,0x15007004),(0x302b002006001,0x15007004),(0x18003002006001,0x15007004),(0x4003002006001,0x5e015007),(0x4003002001079,86023)]))) (TN (TN (
  TL [(0x4003010002001,0x1500700f),(0xc003010002001,0x15007004),(0x4003010002001,0x1500700d),(0x3010011002001,0x15007004),(0x4003011002001,86023),(0xaa003010002001,0x15007004),(0x3010017002001,0x15007004),(0x4003017002001,86023)]) (
  TL [(0x4003002095001,0x68015007),(0x400c003002001,0x68015007),(0x40030a2002001,86023),(0x40a3003002001,86023),(0xf004003002001,0x5e015007),(0x400308e002001,86023),(0x7004003002001,232),(0x18003002095001,0x15007004)])) (TN (
  TL [(0x4003002001043,0x6a015007),(0x18003002001043,0x15007004),(0x2c003002001043,0x15007004),(0x4003002001043,0x150070b9),(0x4003002001043,0x5e015007),(0x406c003002001,0x15067007),(0x4003002001038,0x15067007),(0x406c003002001,0x68015007)]) (
  TL [(0x400300200109b,86023),(0xe00402b002001,86023),(0x400302b002001,385031),(0x402c003002001,385031),(0x4003085002001,86023),(0x7004085002001,21),(0x408c003002001,86023),(0x708c003002001,21)])))) (TN (TN (TN (TN (
  TL [(0x4003002001005,0x150e0007),(0x302b002001005,0x15007004),(0x4003002001005,0x150e1007),(0x2c003002001005,0x15007004),(0x4003002001005,0xe2015007),(0x3010002001043,0x15007004),(0x6c003010002001,0x15007004),(0x3010002001038,0x15007004)]) (
  TL [(0x41004003002001,86023),(0x402c003002001,0x15007042),(0x42004003002001,86023),(0x40030020010ec,86023)])) (
  TL [(0x3002095001038,0x15007004),(0x30020d2001038,0x15007004),(0x4003002001038,0x15069007),(0x302a002001038,0x15007004),(0x302b002001038,0x15007004),(0x18003002001038,0x15007004),(0x18003002001038,86023),(0x4003002001038,0x5e015007)])) (TN (
  TL [(0x40030020010e5,86023),(0x4003002001043,0xb6015007),(0x406c002001043,86023),(0x4003002001043,0x15067007),(0x4003002001043,0x68015007),(0x30020d2001043,0x15007004),(0x4003002001043,0x15069007),(0x30020e6001043,0x15007004)]) (
  TL [(0xd004003002001,0x6a015007),(0x400302b002001,434183),(0x40030a6002001,86023),(0x407a003002001,86023),(0xd004003002001,0x5e015007),(0x40030ad002001,86023),(0x40030ae002001,86023),(0x4003072002001,0x5e015007)]))) (TN (TN (
  TL [(0x4003010002001,0x150070ac),(0x3072010002001,0x15007004),(0x4003010002001,0x1500700e),(0x302a010002001,0x15007004),(0x4003010002001,0x150e0007),(0x302b010002001,0x15007004),(0x4003010002001,0x150e1007),(0x2c003010002001,0x15007004)]) (
  TL [(0x2c003002095001,0x15007004),(0x4003002095001,0x150070b9),(0x4003002095001,0x5e015007),(0x40030020010e9,86023),(0x400c003002001,0x15069007),(0x400c003002001,0x6a015007),(0x40030a4002001,86023),(0x40a5003002001,86023)])) (TN (
  TL [(0x4003002095001,0x15067007),(0x406c003002001,0x15069007),(0x4003002006001,0x15067007),(0x406c003002001,0x6a015007),(0x40030a1002001,86023),(0x4049003002001,86023),(0x4049003002001,7),(0x4003072002001,0x15067007)]) (
  TL [(0xe004003002001,0x5e015007),(0x1900302a002001,0x15007004),(0x4019003002001,86023),(0x1a00302a002001,0x15007004),(0x401a003002001,86023),(0x402b02a002001,86023),(0x2c00302a002001,0x15007004),(0x40030020010ea,86023)]))))
noncomputable def s29_st9 (i : Nat) : List Nat := getW swAt (s29_stT9.get (0,0) i)
noncomputable def s29_hT9 : BTree (List Nat) := TN (TN (TN (TN (TN (
  TL [[0x600300100a,0xea665083a98941,0x4e265241389049],[50335754,0x4e285083a9a941,0x4e2c524138a849],[0x101000f003001005,73750,0xea707243a9b9c7,0x4e321303a9c84b,0x4e341383a9d04d,0xea7a1443a9d850,61468754],[0x1017002005003004,0x1200d006,0xea6a8183a98a05,0xea8035c3a9ba07,0xea864603aa08d8],[0x1017008016003005,0x1200100900b,0x4e288183a99a05,61485273],[0x1017001016004005,0x1d01c01b00b002,0x4e2a8181389205,0x4e36354138d8d4,4112475],[0x1001002016005004,50454539,0x4e2c8181389a05,0x4e3a3643aa40d7,0xea984683aa5119],[0x100f012022005004,0x101900100a00c023,0x1b00601701f002,0xea9e8083aa69c2,0xfa85203a9d987,0x4e3634c3aa8988,0xeaa6360138d8d5,0xeaa82640012059,4182042]]) (
  TL [[0x103100d050019007,0x200e02802701a,0xec4a50003ea840,0xfaa1143b149c0,0xefae61c3b8b086,0x4e4e62403f3009,0xeee663003f300b,0xfb205c3bc89d3,0xefb226013f50d7,0xef4666c3bed89a],[0x101a02800d05000e,33894401,0xec4e5003aac840,0xee2210c3b159c0,0xee281143b49044,0xefba11c3b8c085,0x4e9e61c3bef947,0xee841243bb4848,0xeeea6283bb604a,0xefc213c3bca1cc,0xefc8140139c0cf,0xed922443b61851,0xefce14c3bf3052,62728596],[0x1050027031019007,0xa01b05f06201c,0xec5e6000409940,0xfb010c3beb981,0xfcc50c3bf4883,0xfcc1141393983,0xeeee6303b8d086,0xfae05c3bca9d3,0xeeee66013db0d7,0xef4e66c3bf589a],[0x104705f05c027050,0x2053003062,0xec626003b16940,0x5010508138d842,0x4e6c10c13a7982,0x4e6c1143b4a044,0x4e7033c139b04f,0x4e6c1443bf7050,0x4e6c14c3bf8052,62736788],[0x100c03100a017007,327719,0xec6a5003aad840,0xefca60c3bf3181,0xefde6243bf8187,0xef3084c3bf8a0e,0xefe64683be7914,62700059],[0x100b01600a017007,2,0xefce6043b1b940,0x4e6c61c1405983,0xef3284c3bfa989],[0x100200a01f017007,11,0xec725003aae840,0x4efc20c3bed941,0xefd65181405943,0xeff26203bfb948,0xefa23443bcda10,62888148],[0x100600200b00a003,20503,62904769]])) (
  TL [[0x100f01f00d020006,0x101100302101b016,4,0xeda64443ac2940,0xedaa4543b63914,20713752],[0x100f03100501f003,0x1201603702a010,0xedb27143b6ba03,0xfa4048139b1c6,0xedb636413c18d2],[0x105000103700302a,0xa006053,0xeb0e5043ac3940,0xed3e5103b6e983,0xedbe52413c2145,0x4e6c5283b709c9,0x4f0c12c13be1ca,0x4e70330139b04c,0x4f1053413c384d,0x4e6e338139b00e,0xedca1443b71850,0xedd23483b73852,0x4e6c150139b053,62347604],[0x103100f01f017003,0x12016005010,0xeddc7103b6b9c1,0xedde348139c1c5],[0x600300a,0xed425043ac4940,0xede211413c7942,0x4e701183b79945,0x4e7012413c8946,0xedee22c3b7a949],[0x100a01201f00f003,5,0xeddc8083b6c9c1,62200087],[0x101b01f007005003,0x1000a006002,0xedf68043b7c9c1,0x4e6e34813bf091],[0x101000f00b017003,73733,0x4f281343b6e9c1,0xedfa34813ca84e]])) (TN (
  TL [[0x101001200802a005,0x1602c00100303f,0x4e704443b23891],[0x100f019013005003,0x1201601b02a010,0xec967143b24a04,0xfac04c3b269c6,0xfca15013aa8d3,0xfd606413918d4],[0x100105001300302a,0xa006053,0xeac25043ab0940,0xeca25103b27982,0xecaa5243b29945,0xecb25283b2b9c9,0x4eb21303b2d9ca,0x4eb4134139c0cc,0x4eb61383b2e94d,0xecbe538139b8ce,0xecc614c3b30852,0xecce5503b32854],[0x101f00a006017003,0x101600501001b00f,18,62081473],[0x101001b00f017003,0x12016005,0xecd87103b249c1,0x4ebc1343b371c5],[12298,0xecde5043ab1940,0xece61143b38942,0xecee1183b3a945,0xecf61243b3c946,62122313],[0x100b01900c005003,0x1601b00f01f00a,0xed028043b3f9c1],[0x101900501200f003,0x1300a025,0xecd880c3b259c1,0x4ec225c03ea04e]]) (
  TL [[0x100501f05b01d01b,24656,4208960],[0x104602001101b01f,0x100500f047014021,49153,0xeeb24440409940,0xeeae4503bab113,0x4f824603bad915],[0x100605305000102a,10,0x4e6a10c1391042,0xed6e51013b0044,0x4e6a0143b5c9c4,0x4e6a130139104b,0x4f84134139c0cc,0x4e6a03813e194d,0xeeba140139b8ce,0xeec21483baf851,0x4e6a150139a853,62593364],[0x101902201f017004,0x100104003101400c,0x3801100a01b006,0xeeca6083bae980,62601736],[0x101f031027017004,0x1001019011007038,81930,0xeed26083baf980,20562440],[0x103100b01701f008,0x100101400a00c05a,69638,0xeed660c3bb0980],[0x100601601401f011,0x3103800100a020,0x4ec02183bb1980,0xeeda45413e3095,20562200],[0x100203700b017003,0x101000f00a006001,73733,0xeb527183ad69c1,62617810]]))) (TN (TN (
  TL [[0x100500800301602a,0x43009039001,0xead87143ab5145,0xeb2a238040694b,0x1036040139410e,0xeb3036403ed011,0xfb416c3acd0da],[0x101500300100502a,0x4703104601f,0x101a5183ab7145,0xeb3a7303acd9cb,0xeb424343acf88d,0xeb464383ab088e,0x101a0440403810,0xeb4e3603ad30d7,0x102656c040385b],[0x100300101600502a,0x43048039015,0xeae05143ad4904,0xeb562383acf1cb,0xeb0e23c139590e,0x100e0403ad690f,0xeb6035c03ed011,0xeb683683ad90d9,4116571],[0x100301b01302e02a,0x1c01902c02d001,0xfac5043a9c880,0xfac0103ab8983,0xeaea5140403845,0x1026518040c046,0xeac261c03eb147,0x100e52c3acf989,0xeb6a33c040994c,0xeb7483c3adb98f,0x100e5403add8d0,0x10265443ade8d1,0xeb828483adf992,0xeb8634c03eb013,0xeb8a3500403814,0xeb8e3580409815,0xeb963603ae48d7,0xeb9a1680403819,0x102656c040385b],[0x102a01b013050019,0x100600b00100201c,10,0xeae66083ae7940,0x4e5c1103ac5843,0xeb4261c3ad1986,61769810],[0x101f01500400502a,49,0xfb45183abc145,0xeb824343adf88d,0x4e4a7400403810,0x4e4e74403ed011,0xebac35c3ae9916,0xebb23603aec117,0xfb416c3aed918,4233563],[0x100100301f02a037,0x5103103802c02d,0xfac004138c880,0xfac01003eb003,0x100e1143aca984,0xfb40183abc945,0xeb0e61c03eb147,0x100e52c3ad598a,0xfac03803ed14c,0xfac1403ada8ce,0x100e5403adf0d0,0xebba34403eb051,0xfac04803ed151,0xebbe64c3ae18d2,0x100e0501398a13,0xebc225803ed015,0xebc61600403817,0xebca3640403819,0xebce36803ed01a,0x10a256c03ed05b],[0x103703802a03101f,0x1002050003051001,0xa006053,0x4e6a5043af4940,0x4e5060c1391042,0xeb5a618139b146,0x4e6e3381395988,0xebd6348139c08f,20562131]]) (
  TL [[0x101a00a04001b011,0x50019001016028,0xee468003b90980,0x4f322140414843,0x4f0626013d2a09],[0x102804701101a005,0x103100c001003040,286751,0xee4a4540406940],[0x101a00205001900a,45057,0xeb2e5003aa2840,0xed4a6083b54981,0xedfc21413d3843,0x4f501203b93986,62474703],[0x100100301f01600a,8272,0x4f446083acc940,0x4f061181394183,0x4e7022013d5187,62478732],[0x101002100f009016,0x1901b008011003,0x4f5a45413d6111,0xee5845c3b95116,62482712],[0x100605305000102a,10,0xed181103b80843,0xed5a7103b55944,0xee425143b84045,0xee5e1303b919c5,0xee64134139c0cc,0xee6a1383b9994d,0xee6e538139b8ce,0xee7614c3b9c852,0xee7e5503b9e854],[4106,0x4f6250413b5041,0x4f6450813cd842,0x4f6652413cd849],[0x101405a01b017008,0x100103100c04001f,0x1100a006,0x4f2e20c3b9c980,0xee8260c03f5943,0x4eec7243b81884,0xee8a76c3ba2209]])) (TN (
  TL [[0x101300a016012010,0x5001901c003015,0xecb68043b2c9c1,62116355],[0x101b00f012017005,0x100305a01601f00c,0x1300a031006,0xecc270403f5941,0x4ec260c03ea143,0xed2080c13b31c3,0xfa85240403947,0xfd65383b48989,62167438],[0x101b007017005016,0x100a00b003012010,19,0xed2a80c3b319c1],[0x100a00701b00f012,0x100600c003039010,0x1901301601f,0xecf880c3b329c1],[0x101b00601001600f,0x5001901300300a,0xecfc80c3b339c1,62175512],[0x100500300e018006,0x2500401401f,0xeace7003ab2940,0xed3444c3b4c910,0xed3a4543b4d914,62189847],[0x101f00501200f003,0x3700a006018,0xed448083b4f9c1,0x4ee2250045b04d,62200087],[0x100501a00300e00d,0x1f016004011028,0xead67003ab4940,0xed4e4503b52911,62212373]]) (
  TL [[0x100a00600b002003,0x1201000f,0xee8e1343bc69c1,0xef1e34813ea84e],[0x1019038002017016,327729,0xef225043aff940,0xee382143bca181,0xee8c1243bca946,0xef303403bbc98a,0xef364443bcc8d1,0xef3e4483bce8d2,62720404],[0x102102001b00700a,56,0xec025003aa3840,0xef4a6043bd1941,0xef4e5183bc8085,0xef163303bd4986,0xef2e2483bd09cf,0xef5644c13bf093],[0x1b01f00701600a,0xef5a6083b01940,0xef1622c3bd7987,0xef662383bd898c,0xef342483bda90e,62710034],[0x100100305001900a,11,0xec0a500138f040,0xeda66083bdb981,0xef726183b8e843,0x4f8c1203bac987,0xef3c2483bdd9cf,62757011],[327690,0xec0e5003aa4840,0xee3e1083bde941,0xef7e51413d6142,0x4fa45183bb6846,0xef402303be0949,62761101],[0x100100301f01600a,8272,0x4ffa6083b04940,0x4f5a60c139c083,0xef8661c13dc846,0x4fa6620139c088,0x4ffc630139c08c,20705422],[10,0xec165003aa5840,0x4f045043b4b841,0x4ffa508139c042,0x4f825143ba4845,0xef8a518139c046,0x4ffc524139c049,62740619]])))) (TN (TN (TN (TN (
  TL [[0x1017001002005004,0x1200f00300a006],[0x1007012027005004,0x100101600a023010,0x17002019,0xeaae8083aaa9c2,0xfaa5203a9e987,0x4e3634c3aac988,0xeaa635c138d8d4,0xeaba2683aad859,61487515],[0x1017008001006005,0x1200f00a00b],[0x1010007008016005,0xb00101700a012,0x4e362483aafa03,0xeaba25403fd054,0xeabc364138d8d7],[0x101700800100a005,0x1201000b],[0x100f02e013005003,0x101b02c02d02a010,73750,0xeac88103ab09c1,0x4e4434c03eb013,0x4e463500403814,0x100e0640406815],[0x100100500300402a,0xd03100601f,0xeaca5143a9b900,0xead25183ab39c5,0xeada52c3ab59c6,0xeae22343ab794c,0xeaec1403ab990d,0xeaf41443abb950,0xeafc35c3abd951,0xeb024603abf8d8,0xeb0a56c3ac205b],[0x101000f037005003,0x103102c02d02a01f,73750,0xeb1480c3ac39c1,0xeb1634803eb012,0x104e05003eb013,0xeb1a15c03ed015,0xeb221643ac7858,61642969]]) (
  TL [[0x100b00a06c028016,0x6053002050001,0x4f6e1183b1f940,0x501812013a8047,0x501a12413aa188,0xef5c62c140704a,0x500a134140584c,0x4ea0140140584e,0xef5a65013a8052],[0x5701f01b007016,0xefee244139b08d,0xeff035c139b0d4],[0x1001063057062016,0x105300a002050003,45062,0xec866003b20940,0xef6062c13aa183,0xefa61343bfe84c,0xeff22383bfa84e,0xeff43403bfb050,0xef5e6503bff052],[0x100600200b00a003,20503,62912961]])) (
  TL [[0x101f008017037005,0x101101b014031001,65551,0xedfe80413c1981,0xee0261c13cb8c5,0x1052530045b14b,0x116c56c3b818d9],[0x101d03700f00801f,0x100a00600c003012,16,0xede480c3b83201,0x4f286283b83987,20765201],[0x103700601f01200f,0xa00305b015,0xedc28043b6f9c1,0x4f382503b7a202,20562199],[0x100c01201f017005,0x101b00600301900f,0x3801003100a,0xee128083b719c1,0x4f3a6203ac6947,0xee1a4643b8598d],[0x1007012031017005,0x103801601f019010,0xa003027,0xee1e8083b729c1,0xeb1e51c13bf106,0x4e6c6343b88988,20730257],[0x100c00b01701f005,0x100600301200f00a,0x16010031,0xeb2251c3b739c1,0x4e6c6383b89989],[0x103101701201f00f,10,0xedd27043b6d941,0xedf08083b77982,0x4e6e3143b51983,0xee2a5203ac9946,0xee0612c3b8b988,0xee1a2403b8c94c,62446036],[0x102000601001600f,0x3803701f00300a,0xedec8083b759c1,0xee3a254045b04d,0xee364583b8f915,20562200]])) (TN (
  TL [[0x1031019007005003,0x1000a00600b,0xed0a8043b419c1,20648013],[0x1019016012010003,0x1300a005,0xecdc80c3b269c1],[0x101000f017002003,73750,0x4ec61343b279c1,20652110],[0x102500501200f003,0x1901301b00a006,0xece080c3b289c1,0x4eca25c03ea04e,62142743],[0x100a016012010003,0x1901301b005,0xece480c3b299c1],[0x101b01200f013004,0x100600c01d01f003,0x1000500200a,0xed148041391981,0xece881013af184,0xed1661c13b10c6,0x4ed484413b1989],[0x101500601301200f,0x101901b00a003059,80,0xecae8043b2a9c1,0x4ed625c3b3b203],[0x101201001b013004,0x100a007008016003,0xf005002,0xecf08103b46a01,0x4ec862413b6187]]) (
  TL [[0x1010008001015016,0x101d04301c005011,0xa00c063019062,0x4f9445c13e4915,0x722683bb8918],[0x102706205c01c00a,1,0xeee65043ad7940,0x4f1410c3bba981,0xeeee5183bb8085,0xeef624c3bbc9cf],[0x100302705001900a,45057,0xeefa6043ad8940,0xeea261813e7043,0xeefe73c3ba7987],[0x105700301f01600a,33882113,0x4fa06083ad9940,0xeee261c139c083,0xef0263013e4988,62642318],[0x1001014021011016,0x100600c04801901b,57,0xeef444c13e9111,0xef0045813e9915,0x4fa84603bc1117],[0x100305001b01700c,40961,0xebee500138d840,0xef0a6183bc1981],[0x101c01f050017007,0x6001003,0xebf2500138d840,0xef126183bc3981,62675348],[0x101f01c02101601b,0x601d005050,0xef164400409940,20562200]]))) (TN (TN (
  TL [[0x101500801600502a,274489,0xebbe2383abe145,0x100e040139890e,0xfb4044139c9d0,0xebe03643af6913,0xebe83683af9119,0xfb416c3afb11a],[0x101b05001d00502a,0x1c01f001003,0xfb45183ac1945,0xfb4530040394b,0xeb8e2383ada88d,0x4e7043c3af088f,0xfb40440403810,0xebf23543afb8d4,0x102656c03ed05b],[0x100301600400502a,0x3101e01f001,0x100e52c3ac3145,0xebfa43c3afd88f,0x10a20440403810,0xec0435c3aff8d5,0xec0c3643b020d8,0xec143683b04119,0x100e16c3b0611a],[0x102e02d02202b02a,0x101701f00305003f,0xa01b053,0xec1a5083a9d880,0xec227083b07982,0xeb1a1103b09a02,0x100e5203ac7046,0xec2e7203b0a988,0xeb762343b0ca08,0xec36634040394d,0x4e7083413a69cd,0x100e03c3ae488e,0x10260443ae5090,0xebf03543afb8d3,0xec3c2643b0e8d8,61929562],[0x100f01200400502a,0x2d00100303f,0xec464403b10890],[0x102c03f02702e02a,0xa031003007050,0xec4a5083a9e880,0xec527083b13982,0xeb1e1103b15a02,0xeb241180409845,0x10265203aca086,0xec5e7203b16988,0xeb5e6303b18a08,0x10265343ade88d,0x4e4e7343b1998d,0xeb9623813a7a0d,0x10260403af184f,0x10260443ae90d0,0xebd84443af3091,0xebf03503afc8d3,0xec3a35c3aff9d6,0xec6e1683b1a859,0xec0266c3b1c89a],[0x100f01200802a005,0x1602d00100303f,0xec7a4403b1d890],[0x100703f05702a016,0x100a00b01b00301f,45,0xec826243b1f983,0xeb9a1343b21a09,0xebba23803ed00e,0xec8a638139b90e,0xfb403c13aa20e,0x4e7043c3af388f,0xfb40443ae7050,0x4e704443af4091,0xebf224803ed052,0xec3e1503b02193,0xec722543b1b855,0xebf435c03ed057,0xec743643b1c059,61872539]]) (
  TL [[0x100705701701b008,0xa001016011,0x4f6e60c3b9d980,20824585],[0x100701404001101b,0x103904301f01200a,0x800600c001,0x4f208243b9e980],[0x102100601401b011,0x5001900100a016,0x116c10c3b9f980,0x4f208243ba4086,0x4f722603ba2896,62540056],[0x100600b013002003,0x101701000f00500a,73750,61675969],[0x105b00104601501b,0x100501401f01d004,0x5903805004000f,0xee964403acd980,0xee9a4503ba6113,0x6236c00051d5],[0x103100104705c015,0x104001101d00401c,0x16051050010005,0xee9e4443ace980,0x4f7645000060d3,0x3e2683ba8915,143770],[0x100302205001900a,45057,0xeea66043ad2940,0xee9a61813ce043,0xeeaa73c3ba5987],[0x1047027017002007,0x6053001003,0x4f7c5083ad3940,0x4f7e11013cb182,0x4e6c51c139c085,0x4f766283ba8987,62568852]])) (TN (
  TL [[0x100100602501b014,0x5001900a,0xed5a8003b55980,0x4ed0210045b043,0xed5e25c13baa09,62228759],[0x101d05b00e004006,0x105001b00100300f,0x1f059038,0xed664503ab6940,62236949],[0x100603802501f014,0x3100a001018,0xed728003b5b980,0x4ef021003ea002,0xed7645c13bc894],[0x101605c00e00400d,0x105001c001003010,0x1f05101d,0xed7a4503ab7940,62257429],[0x101800205001900a,45057,0xeafa5003a9f840,0xed326083b4d981,0xed8261813b8843,20695112],[0x100300d017002007,0x6053001,0xeafe5003aa0840,0xed526083b61942,0xed4821413bd044,0x4ef651c3b53985,0xed6012413be187,0xed7a6283b5e08a,0xed8e6503b63094],[94210,0xeb025003aa1840,0xed925083b52042,0xed3a5103b44044,0xed9a5183b65846,0xed6a5203b59048,0xeda25343b6804d],[0x100301f02500501b,0x1800605001d,0xed8a45c3ac1940]]) (
  TL [[0x101101f01e01b016,0x200c019020004,0xef764443bd0910,0xef624503bd1113,0xef7845813ff115,0xef8e460139b917],[0x101b00605001900c,0x100e02502201f018,83,0xec1a50003ea040,0xef9261c3b089c0,0x4e9a62403f3809],[0x105302500605000e,4120,0xec1e5003aa8840,0x4f3a10c3b099c0,0xef9611c13ce845,0x4e7061c13ff947,0xeecc1283bb2848,0x4e7033c13ce84f,0x4e7034413ce851,20768851],[0x105001f01b01900c,0x5305f05b022,0xec2e6000403940,0xfcc10c3be4981,0xfce50c3be6883,20605315],[0x105305002204605b,12383,0xec326003b0a940,0x50025081400042,0xee1610c139c182,0x500413c3b86045,0x5004144139c0cf,0x500414c139c0d1],[0x100c01705000a007,56,0xec3a5003aa9840,0xef9e2483b87085,62818451],[0x100c01b00a017007,327702,0xec3e50003fd040,0x500a60c13ce981,0xefa66241401187,0xefa2454140320e,62820633],[0x100600b00a002003,23,62826945]]))))
noncomputable def s29_h9 (i : Nat) : List Nat := s29_hT9.get [] i
noncomputable def s29_chk9 (j : Nat) : Bool := stOKF false s29_T s29_t 8 360 s29_st8 (s29_st9 j) (s29_h9 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C9_0 : sp s29_chk9 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C9_1 : sp s29_chk9 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C9_2 : sp s29_chk9 8 16 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C9_3 : sp s29_chk9 8 24 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C9_4 : sp s29_chk9 8 32 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C9_5 : sp s29_chk9 8 40 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C9_6 : sp s29_chk9 8 48 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C9_7 : sp s29_chk9 8 56 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C9_8 : sp s29_chk9 8 64 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C9_9 : sp s29_chk9 8 72 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C9_10 : sp s29_chk9 8 80 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C9_11 : sp s29_chk9 8 88 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C9_12 : sp s29_chk9 8 96 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C9_13 : sp s29_chk9 8 104 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C9_14 : sp s29_chk9 8 112 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C9_15 : sp s29_chk9 8 120 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C9_16 : sp s29_chk9 8 128 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C9_17 : sp s29_chk9 4 136 := span_ok (by decide +kernel)
theorem s29_C9 : sp s29_chk9 140 0 := (range_split s29_C9_0 (range_split s29_C9_1 (range_split s29_C9_2 (range_split s29_C9_3 (range_split s29_C9_4 (range_split s29_C9_5 (range_split s29_C9_6 (range_split s29_C9_7 (range_split s29_C9_8 (range_split s29_C9_9 (range_split s29_C9_10 (range_split s29_C9_11 (range_split s29_C9_12 (range_split s29_C9_13 (range_split s29_C9_14 (range_split s29_C9_15 (range_split s29_C9_16 s29_C9_17)))))))))))))))))
theorem s29_I9 : LevelNF false s29_T 9 140 s29_st9 := levelStepF s29_B s29_W s29_I8 s29_C9
noncomputable def s29_stT10 : BTree (Nat × Nat) := TN (TN (
  TL [(0x4003002001005,86023),(0x4003010002001,86023),(0x4003002001043,86023),(0x406c003002001,86023),(0x4003002001038,86023),(0xf004003002001,86023),(0x4003002095001,86023),(0x400c003002001,86023)]) (
  TL [(0x402c003002001,86023),(0x7004003002001,925717)])) (
  TL [(0x4003002006001,86023),(0xd004003002001,86023),(0x4003072002001,86023),(0xe004003002001,86023),(0x400302a002001,86023),(0x7004003002001,86240),(0x400302b002001,86023),(0x7004003002001,86241)])
noncomputable def s29_st10 (i : Nat) : List Nat := getW swAt (s29_stT10.get (0,0) i)
noncomputable def s29_hT10 : BTree (List Nat) := TN (TN (
  TL [[0xb00200a003001,0xea6880c3a99202,0xea668143a98a04,0xea6e51c3a9a986,0xea705243a9c948,0xea7613c3a9d14a,0xea7e1403a9e94f,0xea861443aa0950,0xea881483aa3151,0xea8e14c3aa2952,0xea781503aa4953,61469012],[0xb00200a001,0xea961083a9a880,0xea9e10c3aa6942,0xea981103aa8943,0xeaa01143aa7144,0xeaa651c3aa9145,0xeaa85243aaa948,0xeaae12c3aab14a,0xeab652c3aac8cb,0xeabe3303aae84c,0xeab01343ab094c,0xeab85343aad0cd,0xeac03383aaf04e,0xeac613c3ab114e,0xeace1403ab294f,0xead61443ab4950,0xead81483ab7151,0xeade14c3ab6952,0xeac81503ab8953,61550932],[0x100a050002017003,1,0xeaea7043ab9941,0xeaf260c3abb8c3,0xeafa3103abe203,0xeb023143abf944,0xea965183ac1945,0xeb0e5243ac2987,0x4ece1303ac494a,0xeb1a5343ac584d,0xeb225383ac784e,0xeb2a14c3ac9852,0xeb325503acb854],[16871426,0xea9a5003a9b840,0xeb101103ac2881,0xeb3c1143acd944,0xeb441243acf945,0xeb4c1283ad1949,0xeb543403ad394a,0xeb5a4443ad58d1,0xeb625503ad8054],[0x100a00b017003,0xeb6a7043ad9941,0xeb6e6083abb8c2,0xeb043103add202,0xeb7a3143add944,0xea9e518139c145,0xeb3a5243adf988,0xeb8212c13cb14a,0xeb86134139c04c,0x4e701383ae294d,0xeb8e14013be14e,0xeb961483ae4851,0x4e7014c3ae68d2,0xeb9e550139c054],[16871435,0xeaa25003a9c840,0xeb141103adf882,0x4f1e1143ad0144,0xeba412413d1145,0x4f1e1283aea149,0xebac34813d314a,0x4f1e1503aec0d3,61786452],[0x100a002050017001,11,0xeb8210c3aed980,0xeb425103ac6044,0xeba25143ae2045,0xebbe1483aef208,0xebc61503af0853,61811028],[0x17001002,0xebce2083aa9940,0xeb485103ac7044,0xeba65143ae3045,0xebd65283af4949,0xebde3443af70d0,0xebe65503af9054]]) (
  TL [[0x100b01700a,0xeade5003aa3840,0x4e701083aca841,0x4f445083ade882,0x4e7010c3b20982,0x4e701143acb044,0x4e7011c3af0846,0xec8a61c3b21947,0xebc4124139c048,0x4e7012c139c04a,0xec306303b0688b,0xec761383b1684d,0x4e701403b1e88e,0xec781483b070d0,0xec2e6503b1f0d2],[0x100b01700a,0xeae25003aa4840,62011525]])) (
  TL [[0x200a00b017001,0x4ece1083afa980,0xeb20110139c043,0x4e701143ad2944,0xebee14013cb145,0xebf61483afc851,0x4e70150139c053,61860180],[0x1700100b,0xebfe20c3aaa940,0xeb505103ac9044,0x4f9051413c8845,0xec025283af6149,0xec0c3483b020d0,0x4f221503b040d3,61884756],[33558551,0xeac65003a9d840,0xeb301103abb881,0x4e701143ad7944,0xebc812413cb145,0x4e701283af8949,0xec1633413be14a,0x4e701503b068ce,61897044],[16822274,0xeaca5003a9e840,0xeb341103b08883,0xeba01143ad9144,0xebcc1243aed145,0xebfc1283afa149,0xec263383b0514a,0xec303443b0b0d0,0xec384483b0d0d2,0xec4044c3b0f0d3,0xec425503b08054],[0x105301700205000a,1,0xeace5003a9f840,0xec465043abe881,0xeb8e10c3b12981,0xec4e5183ae4045,0xebee1203b14986,0xec163303afc04a,0xec563443b060ce,0xec5a14c3b16092],[0x101700a002,0xead25003aa0840,61962372],[0x101700205000a,0xead65003aa1840,0xec625043ac0881,0xeb9210c3b19981,0xeb981143aca044,0xec6a5183ae7085,0xebf21203b1b986,0xebf81283af0049,0xec1a3303b0198a,0xec2673c3b060cd,0xec721483b158d0,0xec7a24c3b1d853,61909396],[0x100b01700a,0xeada5003aa2840,61995140]])
noncomputable def s29_h10 (i : Nat) : List Nat := s29_hT10.get [] i
noncomputable def s29_chk10 (j : Nat) : Bool := stOKF false s29_T s29_t 9 140 s29_st9 (s29_st10 j) (s29_h10 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C10_0 : sp s29_chk10 8 0 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C10_1 : sp s29_chk10 8 8 := span_ok (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C10_2 : sp s29_chk10 2 16 := span_ok (by decide +kernel)
theorem s29_C10 : sp s29_chk10 18 0 := (range_split s29_C10_0 (range_split s29_C10_1 s29_C10_2))
theorem s29_I10 : LevelNF false s29_T 10 18 s29_st10 := levelStepF s29_B s29_W s29_I9 s29_C10
noncomputable def s29_stT11 : BTree (Nat × Nat) := 
  TL [(0x7004003002001,21)]
noncomputable def s29_st11 (i : Nat) : List Nat := getW swAt (s29_stT11.get (0,0) i)
noncomputable def s29_hT11 : BTree (List Nat) := 
  TL [[0,0xea665003a98840,0xea6e5043a9a841,0xea765083a9c842,0xea7050c3a9b043,0xea785103a9d044,0xea7e5143a9e845,0xea865183aa0846,0xea8051c3a9f047,0xea885203aa1048,0xea8e5243aa2849,0xea965283aa484a,0xeaa052c3aa684b,0xea9e5303aa704c,0xeaa65343aa884d,0xea905383aa304e]]
noncomputable def s29_h11 (i : Nat) : List Nat := s29_hT11.get [] i
noncomputable def s29_chk11 (j : Nat) : Bool := stOKF false s29_T s29_t 10 18 s29_st10 (s29_st11 j) (s29_h11 j)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem s29_C11 : sp s29_chk11 1 0 := span_ok (by decide +kernel)
theorem s29_I11 : LevelNF false s29_T 11 1 s29_st11 := levelStepF s29_B s29_W s29_I10 s29_C11
theorem s29_L : LowN false s29_R s29_T 12 := lowSearchF s29_B s29_I11 (by omega) (by decide +kernel)

def stopT : Nat := s0_T
theorem stopB : baseOK stopT [0, 1, 2, 3, 4, 5] s0_E = true := s0_B
theorem stopL : LowN true [0, 1, 2, 3, 4, 5] stopT 11 := s0_L
def target : (Fin 6 → Bool) → Bool := fun x => (18368189366392096904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def graph : Sig := W stopT
theorem graph_proper : proper graph := (baseOK_ok stopB).prop
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [←theList,List.map_ofFn]; rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem theTable : ∀ r : Row, bit r graph = target (sample r) := by unfold target; decide +kernel
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C)
    (i : Nat) (r : Row) : bit r ((execute C.gates theInputs).getD i zero) =
      (C.wires (List.ofFn (sample r))).getD i false := by
  rw [←b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]; rfl
theorem physical (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u=false → ∀ g ∈ C.gates, isNot g=false)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x)=target x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u graph k theInputs.toFinset := by
  have b := baseOK_ok stopB
  have goalEq : (execute C.gates theInputs).getD C.output zero = graph := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable r).symm)
  have out := get_rep (u:=u) (execute C.gates theInputs) C.output
  rw [goalEq] at out; unfold Repr at out
  have pg : bit 0 graph = false := by change bit 0 (W stopT) = false; have := b.plain; unfold plainWord at this; simpa using this
  rw [nrm_id pg] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u:=u) C.gates theInputs legal mono graph_proper (out.resolve_right (fun h => h graph_proper))
  have ns : theInputs.all plainWord = true := b.plainR
  rw [nrm_map ns] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩ := b.ess a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {L : Nat} (low : LowN u [0,1,2,3,4,5] stopT L) : ∀ k, k < L → ¬Live u graph k theInputs.toFinset := by
  intro k small run
  have steps := list_run run theInputs (by decide +kernel) rfl
  obtain ⟨q, bank, built, hit, limit⟩ := contraction (observe_proper graph_proper) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit; omega
theorem mtopL : LowN false [0, 1, 2, 3, 4, 5] stopT 12 := s29_L
theorem tooSmall (h : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11) : False := by
  classical
  obtain ⟨C,legal,hs,correct⟩ := h
  have hs' : C.gates.length ≤ 11 := hs
  by_cases mono : ∀ g ∈ C.gates, isNot g = false
  · obtain ⟨k,hk,run⟩ := physical false C legal (fun _ => mono) correct
    have le := List.countP_le_length (p := fun g => !isNot g) (l := C.gates)
    exact excludes (u:=false) (L:=12) mtopL k (by omega) run
  · push Not at mono
    obtain ⟨g,hg,hop⟩ := mono
    have lt : C.gates.countP (fun q => !isNot q) < C.gates.length := by
      rcases Nat.lt_or_ge (C.gates.countP (fun q => !isNot q)) C.gates.length with h | h
      · exact h
      · have eq := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length h) g hg; simp [hop] at eq
    obtain ⟨k,hk,run⟩ := physical true C legal (by simp) correct
    exact excludes (u:=true) (L:=11) stopL k (by omega) run

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [5, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [6, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 12]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [13, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [15, 9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by unfold target; decide +kernel⟩

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 12 ≤ t := by
  intro t h
  by_contra! small
  obtain ⟨C, legal, size, eval⟩ := h
  exact tooSmall ⟨C, legal, by omega, eval⟩

end PEqualNP.Outside.V_meta_79144__k12_aux

theorem PEqualNP.Outside.V_meta_79144__k12 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366392096904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18368189366392096904 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_79144__k12_aux.upper, PEqualNP.Outside.V_meta_79144__k12_aux.lower⟩
