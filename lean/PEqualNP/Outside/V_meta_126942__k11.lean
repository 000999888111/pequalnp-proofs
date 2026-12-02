import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_126942__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

-- Backward extraction: NatReach d roots p bank + Avail d bank T -> RunD d (T &&& d) s ws!
theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

-- Essential variable lemma + lower_slice + lower_base + lower_iso!
theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

-- moveBits & lower_iso!
def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

-- lower_slice!
def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

-- poolCut (compact 52-bit hint!) + covers + eval6 + bar!
def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

-- covers, eval6, hw256, hk, bsr, bar, bar_all!
def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

-- Fast bitmask-decorated covers (150x faster than per-pair testBit!)
def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

-- Bridge: HasCircuitSize 8 fG s -> Lower mask256 xs256 (enc256 fG) lb -> lb <= s!
def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
    -- Use gvN_step directly on roots=roots:
    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xff0ff000ff0ff000ff0ff000ff0ff000ff0ff000ff0ff000ff0ff000ff0ff000
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xff00ff00ffff0000ff00ff00ffff0000ff00ff00ffff0000ff00ff00ffff0000
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x4545000045450000454500004545000045450000454500004545000045450000
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x5505f0005505f0005505f0005505f0005505f0005505f0005505f0005505f000
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xffcf3000ffcf3000ffcf3000ffcf3000ffcf3000ffcf3000ffcf3000ffcf3000
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xff00ff0055550000ff00ff0055550000ff00ff0055550000ff00ff0055550000
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff00ff00ff0ff000ff00ff00ff0ff000ff00ff00ff0ff000ff00ff00ff0ff000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x4444000055550000444400005555000044440000555500004444000055550000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xffcc3300ffff0000ffcc3300ffff0000ffcc3300ffff0000ffcc3300ffff0000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x5545300055453000554530005545300055453000554530005545300055453000
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x4444000045450000444400004545000044440000454500004444000045450000
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x7744330055550000774433005555000077443300555500007744330055550000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x5f00ff005505f0005f00ff005505f0005f00ff005505f0005f00ff005505f000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xffcc3300ffcf3000ffcc3300ffcf3000ffcc3300ffcf3000ffcc3300ffcf3000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x5744330055453000574433005545300057443300554530005744330055453000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_28
def pairsG : List (Nat × Nat) := [(0, 16), (4, 12), (8, 12), (8, 24), (20, 16), (20, 28)]
def r1sG : List Nat := [0, 4, 8, 8, 20, 20]
def r2sG : List Nat := [16, 12, 12, 24, 16, 28]
def mpG : Nat := 0x3f
def pool6G : List Nat := [22076468498448]
def xsM : List Nat := roots_28.map (· &&& dom_28)
def goalM : Nat := goal_28 &&& dom_28
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4947a2ab
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444000220022010101010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 29 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30332
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39ba6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 3 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 3 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 3 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 3 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_28 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_28 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_28 goalM u ys) : RunD dom_28 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_28 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 3) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_28 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_28 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_28 roots_28 goal_28 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_28 goal_28 := by
    have h0 : isConstB dom_28 goal_28 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_28

theorem low_28 : Lower dom_28 roots_28 goal_28 4 := S_28.noCircuit

def isoMv_56 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_56 : Lower dom_56 roots_56 goal_56 4 :=
  lower_iso isoMv_56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 16), (2, 18), (6, 22), (17, 16), (20, 16), (19, 18), (20, 22), (23, 22)]
def r1sG : List Nat := [0, 2, 6, 17, 20, 19, 20, 23]
def r2sG : List Nat := [16, 18, 22, 16, 16, 18, 22, 22]
def mpG : Nat := 0xff
def pool6G : List Nat := [25387938615312]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0000f000f0cc00ccaa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8d4a6a8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc4e600
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 2 0) :: stateWiresD n (ids >>> 2)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 2 0) :: stateWiresS n (ids >>> 2)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 2 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | _ => 0
def CH : Nat → Nat → Nat
  | _, _ => 0
def CV : Nat → Nat → Nat
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 1 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 5 := S_23.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(0, 16), (4, 12), (5, 13), (8, 12), (8, 24), (9, 13), (29, 13), (17, 16), (20, 16), (20, 28), (25, 24), (29, 28)]
def r1sG : List Nat := [0, 4, 5, 8, 8, 9, 29, 17, 20, 20, 25, 29]
def r2sG : List Nat := [16, 12, 13, 12, 24, 13, 13, 16, 16, 28, 24, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [32010878849040]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 34
  | 5 => 19
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfb4375fcf247dfc6eda2b1e5ecbbbbbeec73bb34e8a74740e2ea7789e2b40b1fdc9a0b92da8a0e89d9eee153d7bc89c9c7bdc879c2bd6baeb5efa0dab544ddc9ade290bda89ed4e6a5fc9022a4e6fa879fa33eb09699e0868a321c1e803cf6fd62a03cb3592c997757a08a914ea4f45b39ba17a02d9855e71fed798611a1f25e0b1eb8770b029ccb
  | 5, 0 => 0xdc9a0b92d7564fbba05e836f9d29867a95e373678ff03746872b0d7a865805667f3a6b5974bc40266b7d44eb68219fae64e0fdab57a08a914ea4f45b43d60cad29faf0d111a1f25e0a23838c
  | 6, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c0022222222ccccc0c22220000cc00cc0303030308888cccc0003333
  | 0, 1 => 0xc000c30300000cc00c00111100004444444403300330c0c0c0f3330000
  | 0, 2 => 0xcc0000033303330c8c8c8cb2003200c0c0c00333030300ccc0ccf3033303
  | 0, 3 => 0x33332222cc88cc8b3333300
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x408cf44192a440d694438e644344644088a4408eb440c4c4188c0440cc9440c4144096a4199204408e6428c444188204
  | 4, 0, 1 => 0x440464c5c46428dc64458e6411cc04454e64408ca445046441cc9440e664448664408d14440c94408e44119404189604
  | 4, 0, 2 => 0x18880440c894
  | 5, 0, 0 => 0x40c4732a2c3119503a88ca8188c95020623269031194a8188ca81dc46540c4652a06230140311808040cc9440c4e32810311100811cc88c8c465
  | 5, 0, 1 => 0x10232900818969840c465
  | 6, 0, 0 => 0x40c464
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x840ce4fc6cc0c78b46cff03f
  | 0, 1 => 0x306b40c4030031b3874b9fc0
  | 0, 2 => 0xc40f7efe6c60b40f467bfcf9
  | 0, 3 => 0xfe4cfcff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa6e064fff000e7ea6e06e06e
  | 0, 1 => 0xa00e7ef91f9b181591f91
  | 0, 2 => 0xe10e7ea6ea6ea6ee7e591fff
  | 0, 3 => 0xff5e7efff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 27 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 27 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 27 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 27 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 5 0) :: stateWiresD n (ids >>> 5)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 5 0) :: stateWiresS n (ids >>> 5)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 11
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf0d483acd7564fbbbf82ab95b25d3a2c9a44d01086580566785c93537184a9af2d78590c29faf0d1159ce3aa
  | 5, 0 => 0xdf04d5e29655067c8c6034cc2e4aa4b6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_28 roots_28 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 34 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 34 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 1 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 6) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 7 := S_29.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(0, 16), (2, 18), (4, 12), (6, 22), (8, 12), (8, 24), (10, 26), (14, 12), (14, 30), (20, 16), (20, 22), (20, 28)]
def r1sG : List Nat := [0, 2, 4, 6, 8, 8, 10, 14, 14, 20, 20, 20]
def r2sG : List Nat := [16, 18, 12, 22, 12, 24, 26, 12, 30, 16, 22, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [22076367571984]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf71bec77
  | 4, 0 => 0xecbe9476ad69f779586372363f662658
  | 5, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a000155568282828500050008888888955540002a802a8045454545
  | 0, 1 => 0x550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x25384213741536425434
  | 5, 0, 0 => 0x21534
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x731fff8c1801cae001f01fb
  | 0, 1 => 0xe0f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x263094d9c99454af6b9f476b
  | 0, 1 => 0x60b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 4 0) :: stateWiresD n (ids >>> 4)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 4 0) :: stateWiresS n (ids >>> 4)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91c84f0f7187bfdd2116db90740b530cbf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_28 roots_28 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 5) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 6 := S_30.noCircuit

theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x202020202020202, 16, 17)] (by decide +kernel) (by decide +kernel) low_56

theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101010101010, 8, 12)] (by decide +kernel) (by decide +kernel) low_56

def isoMv_51 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_51 : Lower dom_51 roots_51 goal_51 5 :=
  lower_iso isoMv_51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def isoMv_58 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]
theorem low_58 : Lower dom_58 roots_58 goal_58 6 :=
  lower_iso isoMv_58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 16), (2, 18), (4, 12), (5, 13), (6, 22), (8, 12), (8, 24), (9, 13), (10, 26), (14, 12), (15, 13), (29, 13), (14, 30), (17, 16), (20, 16), (19, 18), (20, 22), (20, 28), (23, 22), (25, 24), (27, 26), (29, 28), (31, 30)]
def r1sG : List Nat := [0, 2, 4, 5, 6, 8, 8, 9, 10, 14, 15, 29, 14, 17, 20, 19, 20, 20, 23, 25, 27, 29, 31]
def r2sG : List Nat := [16, 18, 12, 13, 22, 12, 24, 13, 26, 12, 13, 13, 30, 16, 16, 18, 22, 28, 22, 24, 26, 28, 30]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [34218525593616]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 63
  | 5 => 209
  | 6 => 156
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfedf6901f862cc77f4bd25edef945c97ee08a237e61ee294e4eb42a5e4251acae199ef17e007276ddc7baa1adc1ca0ccd4adb43bcd510555cca8c5f6c8e293b3c720d985c35a20d0c19ce774bf2ad2d7bbe92f37b518292fa9aeb2e3a7b135b59f93335d9c95300a9c740b829c61d99d9507132590ac8b368fed7c9e88fe8cec88bf988679d40364762ff76f75660e2a726516d371224862691ee50e665b39bd65c6e9d264cb1ba06155963460457cfc5902faa158d6906b559cdfe653c52d9c533477f64ece41ff4eb136d84b017fd740ccc735311fdcae306e03592a252b4127409bd72367abcf1ff0729f1fa5380b1bb47f7b193f210d01baf686
  | 5, 0 => 0x435fc70c42c5acaf428d989c41c8efa7410fae653f73e6823e0b47533d61efc53cf59b803bfb8d6d3aacb4f7392b0e6a38371bee378c1b0b373ed04d35a0f1f13311365a32dd3ee93248e3cb3215589e2fdcee3c2fbc1afa2f6074fb2eab00632dc1c4a52ceb82292a252b4129ed984f28f7e976286e01ab26d5d4e5256f9456247cc0eb20abe0a31fb5ca211c3723c71bae10a41b3333781ae126f51823ef8b17e6405a17b1bde2171a6e401610ad0d12fac5c612eb2047127d487911bbf7ff119d68420fa97ca70e8420650caec5ce0b4f98c109cec84108d8769f088bed700776a8b9071d5a3b0689a40105cc285c025fdbb0025dc5c70174bb5700601fdc
  | 5, 1 => 0x95b6fd7c93f241e092daf8669190f425903955ea8e6344938e546c498d938b508cf3f1128acfdfff8a5ce42d85b10648842e50c9842d2a0f82edf79c8237db208070fc6a7fb7379f7e8f2c467e3570eb7de578b17cdd93a17cd46ea87b00e94779772173790a9d1475611ce673b0c00f72fdbff87255ed0b7225db9b719a64316f23e7886ed8eb916d3267f56c1540406b4d523e6a29729868b818d9651bb0fc623a5b1f615b868a5902faa158f770b157eef64455d6da1255b3a445554f6acd550d7fce51e7c38651e6ab0a4fd7d7484dd376be4c9edd784c2319e74c06f15e4b017fd749bc846b49a89f24487e9af6483986cb47b2297b45103861446e60fc
  | 5, 2 => 0xefd2d2e9e9a4b474e773e703e6946fc4e5924ae2e46cd8a6deae46badd84428cdcbeda5cda15dff7d8656ea2d580df38d570c587d4193d78d3f9f4f4d2179f21d201ca2dd1559227d0c9e71ccf27ed6fce063bcbcde5609bccf0f714cc1e6727caef1260c92e687fc6bc81f1c4e295d2c41e0c58c36bcc95c0d1327cc059c654be19dfc8bcdf327ebc9d0703ba1b872db96245ebb660c52bb5b4874bb59c7568b5213178b515e3a4af81fc54acc34811abfcc01ea80eb280a708d8e7a6f4c566a646d908a3616c38a28e8f6fa09b4a5ba053e4bb9fdbc5ae9ea31e229c9cd2af9c9066309bc5ed9b9ae143d89a0787bf97ff76a09791ed7c966691b995c0f2b2
  | 5, 3 => 0xff3ad533ff279f43fd6f0053fd3d66c5fd0e8560fba6e3a0f9c4a22cf8578d44f83a821df6f65b19f5ce7a34f5573c97f489cb05f3c2a8baf35380cdf0a81ff2f022270d
  | 6, 0 => 0x6e312aad6c6f13c16be43cfb6add4a646808ddca670b0b7066bb1336650d8ca263f4caac62446dd561b03f6d5f84236f5d0a1a1c5c34cd1358c26794556b85ef526e3f6d5171b7b94f6731104e9ea6914e94281c4c67d2ee4c17dab449a89f2449a52f4246261df444686d6243932059435fc70c4188c1e5407b37a23fd137863f4a3df73d11f78b3c94afaa39c2a12f393824c038dfb905359062a93134c16c2e71161b2e0794482cde55712c50a23e27d98ae827bebc3025bdec562515df9724da2cc6248a348c21c6893b1e2ba0b81d3eae291ceeb5ef151f2527105d54730cb5dee50974d4bb090f69180752e6ef07433e0205db9c42042f0bce028c45e6
  | 6, 1 => 0xd523cb02d4876499d36f260fce52c4face060c30cba2ea2cc5375be9c4ba6a74c174aab4c13b0927bf55ea1abc0693bebaa62ab4b8cdcf28b7fd87f4b61e7e95b58372c9b331484eb1391e7cb0a6a580af58523bade2fa2facc34811ac6dc52ba9e72701a99b710ca973f1b5a8c42078a892e44ea4154404a23928b7a18c6593a09b4a5ba096d74e9ee863539e13164a9d7cd1db9d5a4f729d4bf3ff9d2cc44c9d0fb10899c05aac97d8addb94d5951791223d358bf7695e8a5ce42d8508766b839f2b3c82ac164c825980d980abcf997f95d5887f5cbff07de578b17d2e058d7a9622557a04c1c179093126776eabe0764585d575cca94a736c0bfb7308fdf9
  | 6, 2 => 0xffbd0d8eff95238afed8b612fe96cb13fdf2ee4ffb6ff64ffab66673f9818a2df7af5776f62828bdf5573c97f4e7e3c8f414322beea19148ee9983a6ede85006ec4ef7f4ec16e3e1eba23326eb523aece67ee6c5e5514195e214b9b9e05b7550de666465d8344ba8d74b0fead55cb1a2
  | 7, 0 => 0xed53d943ea902df2e269044ad5d7a2ceceef2316b98e8086b41bdfa3aacb8ff0a78f0814723d966c62f72036599be9b2569c8b90564c93562c35619114e17f6b09e2bbbd090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303030ffcfffcfcfcfcfcfaaaa0000ffff0000ff00ff00cfcfcfffaaaaaaaa
  | 0, 1 => 0xcdcdcdcdcfffcfff00f000f0f000f000cfcfccccff0fff0f55555555ffcf0000
  | 0, 2 => 0xaaaa0a0aaaaafffff0f00000cccccccc55550000aaaa8a8affcfff00ff00f000
  | 0, 3 => 0xcccfcccfffcfcfcfcf00cf00ffcccccc00ff00ff0000ffffff0000fff0f0f0f0
  | 0, 4 => 0xaaaaaa00cccfcfcfcfcccfccaa8aaa8aff0fff00f0f00f0fff0ff000fa00fa00
  | 0, 5 => 0x300030efef0000aaaaa0a0ffffcfcfcfcf00000fff0fffffffff00ff000000
  | 0, 6 => 0xf0f0ffff0000f0f00f0ff0f0f0f0f000cfcfcf00f00ff00fcfcfcfccf0c0f0c0
  | 0, 7 => 0xf0f0000aaaaafaf0f000f00fafafafaf0c0c0c0fffff0f00f0f0f0ffffcfcfc
  | 0, 8 => 0xfff0f0f0fff0fff0afafafafaaaafafaefefefefffffaaaaccccccfffff00000
  | 0, 9 => 0xfafaaaaaf0f0a0a005050505fff0ff000f0fffff0000ff00ffff0f0fcccccfcf
  | 0, 10 => 0xf0faaaaa000ff05ff05fffff000ff0f0f0ffffaf0f0000f000f00ff00f0
  | 0, 11 => 0xffeeccccffaa0000fffafffaaaaaaafffafa00000f0f0fffff00ffff55555050
  | 0, 12 => 0xf0f0f0ff55555500ff00ff0f00333333000f0f0fffaaffaaf000ff000f0f0f00
  | 0, 13 => 0xff0000f0a0f0a000005555ffffffaaf0f0f0a0000000ff00fa00faaaaaffaa
  | 0, 14 => 0xfffffafaffaaaaaafaaafaaa00550055fffffff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6442804064028040630289406307804061828040618289406382804061400d40628280406302844063058040628289410082804060800740618284406080804
  | 4, 0, 1 => 0x68028040630f8043808c164067810040618e8043808c1340414b1a4041421a40a00d9a43260a0040c202804060829742a30a164063028042a30a13406082924
  | 4, 0, 2 => 0x4b82804061449b406082ad458095804141401a4061402a452a0280406082a7406093004061421b40629280406082a44068c28040488a004041449a40684a004
  | 4, 0, 3 => 0x450035406282844580c30040671a004181401a4041558440609980406c8a00406182a440c1401a406098804060829640608293406c02804061402f4
  | 5, 0, 0 => 0x628c1408a0ca0054e5418a041402ba2054a005060828472a08c15285954a82801ca830a01c9b5060858072a0ca8c281141b8380802823050b3650460a9426a09b9400d948182800d2830414e805
  | 5, 0, 1 => 0x845461400a0ce0230114182310402ba8008a0050630a007ea0c11828f9419412e4da83041403d50660a041aaf06140069418228b5ca833030a2750609e0500a28a0072695d15185002830461d805
  | 5, 0, 2 => 0x640a9400a0c10512e54182307c02c7045001a50608a1672a0cc0c28b54186041402832a30a095071861408a0c1058a014003141402032060a2d50460a4434a0c11426e5418a30140283050c2805
  | 5, 0, 3 => 0x628c1400a0c614013541cc1850028c2801c9a5066061426a0cc141235611c04600283043028050630a0096a08c142d294190305022831460a095920c10500a0c118900150182800d282685001a5
  | 5, 0, 4 => 0x630a00a2a0cc14014141cf185002a950d0a005305021b34a0e70c2801418a2811cac9045003f5000c3050080c1050069419828006a833030a165067011812a0c3180a0141b71850028304d0a275
  | 5, 0, 5 => 0x754c1400a0c13428116a022a500283685001b5071c11408a60a00546941d304500283a408a0050640c1412a0c50500e5400318140203145003d50460a2734a60a1636694198181402838c30a095
  | 5, 0, 6 => 0xb260a0094ab01820a0141823052c2831430a0050628a0072a0c83c28015d022a516a83185023950454a00aeb2418a28014c14126cd28314504b9506a1a1400a0cc0c295954a830513a82305169a5
  | 5, 0, 7 => 0x608c14b8a0c118291141c704504aa906082805063028072a0cc144e6d5d03041402ba0454a045067010072ae8a94006d41182858d2ba056ca00506500391aa0c11401694118284cd2830c140395
  | 5, 0, 8 => 0x3184a0034a0cc1408a9418c2825ca8304d0a005840c10500a0c114018141df046002831852280552a0c1408a0ca9400a940020a00d229bc60a005077461400a08c050069418268504a838030a005
  | 5, 0, 9 => 0x608c00c8a08a04726941825014029400e4d9a50660a1336a0c114018d41820a00da834660a0057408a9412a0c1142ee541824a01ca831850039506082807ea0cc145a6d41e26850028320500395
  | 5, 0, 10 => 0x608c14cca00185006d0182301422ba0628a005066028036a5461400694182302c0283ca60a0050660a0954a0c1150a0141820aac02822859c9a552a0c1412ae8114012d41982858dad42a30a005
  | 5, 0, 11 => 0x71810500a0cc1401a54e023000d282305341a506f0a0054a08a0972694c140034d2981850b1a50680a0072adc614006945182800d298185021a5740ca001aa001820a110182ce5002820a01c9a5
  | 5, 0, 12 => 0x60b59400a0c1144ee541283050b298185049a5000c105128a419c3001418230144a83046078055060a00d4a09418284d41823050b2c6185001a506d061400a0ca04726d41e20414028346500395
  | 5, 0, 13 => 0x3b630a005
  | 6, 0, 0 => 0x608c0c28118182305023960660a00726d81d90460a0060608a8c280181822a5003960660a0037bd818250500396840cc0c280181822801c9b60608c6e28018182305006d600606140069400006082804d80c1182801800304602805
  | 6, 0, 1 => 0x70011828018003041403957408c1400698182301403960608c142c6980032a30a0050660a8c28018182305021a60660a0036698182305000d60460a160069948304d0a006000c11408e5418a0460a006e00c118280180032801c9b5
  | 6, 0, 2 => 0xce02300164830460a006000c11412e554830460a2768408c14006981823030a0960608c1412e58003305000d50608c1401bd818230522806078811400e581c604500396000c518280141dd0460a006000cc0c28115482305001a6
  | 6, 0, 3 => 0x740c115280180032060a0050608a0072f58128305001a6000cc0c282541827830a0060609e1400e59d030460a2d60460a003669818a045003960608c14015d80038c30a0050788c0c280181c63030a0060608c141269aa030460a006
  | 6, 0, 4 => 0x4dcc14006980037830a0050008c1408694182291403960060a00366941bc3030a006000c51400e554835060a0060628c1400e5818230500716520c118281181182a5001a6520cc14006d9d030460a0460460a0034d99d03305001b6
  | 6, 0, 5 => 0xc134280154830460a096c408c140069a302305001a60608a0072699d030460a0960608c3428018182305021b6000e382280141c70460a0060608c142c019d038c08a006060861400e5a483045003960008c142c696103305001b6
  | 6, 0, 6 => 0x7cc1182801ac82305001a6520f118280181823054a04606f1018280181982a5001b6000c61400e54182e460a0060008c14126941182800d4a6066061400e58182b660a006a80cc0c280181825060a046000d018280141de0460a006
  | 6, 0, 7 => 0xcc1400a941c6305001b60608c1401a980295060a0058408c15280181825060a0960608c1400fd8182305049b684094182801813c305001a600e811528015d023054a006e80c11828018003305021b5740c13c28018198185001a6
  | 6, 0, 8 => 0x840c11400e580022801c9a50609b98280180030460a1350608c14013581cc0460a0060460614006981182801c9a60608c14012d948304500396740c11400e58003305049b50608c1400d981823054a0960718118281181e2305001b6
  | 6, 0, 9 => 0x608a0072fd81f23030a00607181182825818230500516520cc0c280181829e60a006740cc0c280181982800d8d606f0c14006d81823138a006000c11828595d032060a006
  | 7, 0, 0 => 0x608c15280181825060a0060608c14006da1030460a0060008c14006954830460a006740c118280180033030a0050608c1400698003045003950608c0c28018182305003960609e18280180030460a0950788118280181c60460a006
  | 7, 0, 1 => 0xc11828114003305001b5
  | 8, 0, 0 => 0x30460a005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x68019f2ffcee5bf9fca800ffd001e07f82e5bfffcac88
  | 0, 1 => 0xa92ee77fdffc3a00e601e00b96e25e2ff8c1a9bbfca800
  | 0, 2 => 0xf95101f2ffff3a400549712068001f2b203e5ff0781e00
  | 0, 3 => 0xa96e27f2ffcec0bf07c9f120fc03e005fffc040fe75e1c
  | 0, 4 => 0xf9590152dfcee4bf97cac80f17fc19d278fc5f00781e80
  | 0, 5 => 0x68019f2a003e56047ffff3b940007f87ffffff0780800
  | 0, 6 => 0xcebffe005870c5b0e675e00b96fc182f80ee5bf9641e10
  | 0, 7 => 0x314001f2b7acc00f07ffe9cc83c21fff870c50f1ffdf1e
  | 0, 8 => 0xfebc39fd7ff3e56f5fcbe9cf97ff7ffb222a4b8fff4800
  | 0, 9 => 0xffd9119d3020000b1ff5fe0316ffe005f83ff4f1d497f3
  | 0, 10 => 0x3c7f2b003c0ff1fffe00f153c7fff8700500187e01c
  | 0, 11 => 0xf97e25f2a003ffffe7cac9fffd0006287ffc0fff835214
  | 0, 12 => 0xcebc3e0d4d83c0ff18360ed0143c7f2ffa300ff018a1e0
  | 0, 13 => 0xfc001907820009bbffffe8cebc1000007c3f00e7cbfe8
  | 0, 14 => 0x7ffe9cf95911f2fa201a00bfffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1d59fffffeef8a9800000ffe2a7e87fb2ef8a9800c88
  | 0, 1 => 0xbbe2a777c54c28008621eacbbe2a7ebffbfff9bbfff153
  | 0, 2 => 0x3ab338808559112ffe2a6000003ffffffa1fec
  | 0, 3 => 0xabe227ffc54ec08a07f91520bc026003ab3d08a0671ebc
  | 0, 4 => 0x191157c44eec8a9000c88f5ffdf9c4043d7ff7e21eac
  | 0, 5 => 0x177c54c006447ff153bbe2a677854fffffffa1140
  | 0, 6 => 0xce3d78003ab0c77f7e71ebcbbe2a78bfabeef8a9e71ebc
  | 0, 7 => 0x31c286003220c00a0671ebcce2021fffffcc70a1ff9ffe
  | 0, 8 => 0xfe3ff9fc7ff0c76e5800eacbbfbb7fff76eac8897f1150
  | 0, 9 => 0xce39319c7260c70a1ff1ffc31dfde003ab3ff8a9d59112
  | 0, 10 => 0x3223d7ff7fffffff5e287fc7ff00700185e013
  | 0, 11 => 0xff22a5e84503f8ffe000c88ce202063850fd0ff67ff377
  | 0, 12 => 0xce3d79ffcddfd0ff6006ead01c007e87fb310f5618e143
  | 0, 13 => 0xbc027887ab0001127fffffce3d7800000028008000eac
  | 0, 14 => 0x7ffffff43b91887ab02f009ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 117 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 117 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 117 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 117 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 14
  | 5 => 257
  | 6 => 252
  | 7 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc1691e79bfb6455eb367a3afa352c5c2928b4f197f624d0c640d07783c7f615039bbb5ff2e9d8892290954c81ad5ceba05db9c42034767b0
  | 5, 0 => 0x3d11f78b3ce708423b27f2453acd41973a8e0deb3a7aac2438f835a137be540737b700d3364724a536348a503606a3fc3450673432f3ca582da2906d2c6baf662c183f882856841226b5479225fb20b42569bf0d254918ad249b183d24903f0c2061284f202a09152001e5131f2e8eac1f16380d1de835521de04a9a1dbbc0c31d85073f1b762fc41831419c17ac2d6f17a54eba176e577416cf12af15d708f514e17f6b14392a99137692ce13521a4212b8615111bd14fd1141317210b8ac2510ad91460fff6ae30b4a8d3f0b05641d092fded508beeedb086dc64007c2c1bc07885c5b0691b10e05df7c390396778c028c45e601c9ca6f01aacc5a014a96dc
  | 5, 1 => 0x7cc9a2387b7de2717ae11e407a9031ff78f2baf978775daa77771565769aaebc74855a4a74064f5d723d966c717e4bed70eefa7370d9d4a37076c9ed6e41c01a6de33d316ca149256c6f13c16c102d076af269be6a0382f4696ae81268f51cd56889a6ed65f5b04764e4735c643c1ba2638b72ac623f71866208524c618630446085dbc95bde0d5c5b8df9dd5b0f668c5adeeb925a5a540259b5a0c4599be9b258bc75a65530dc53545498e953f9558e50e9b78250a6630e4faf070a4cfcf6a54c4c3df54af81f344a5a787949f0a5c549d55d0649a10af348c1ab4047d8245d478f8b3b45ace20f448286df42ec4d23427e0f7841f0a5383fa42d243e61b561
  | 5, 2 => 0xbf64694dbf26cbe5bee25f18bdff7995bde1f2cabd9e8954bd467f62bbfdcfaeba9d01ceb7a3286bb73b0e7eb6fda74ab41bdfa3b41917e0b0ca974eb0b0bd70aeafe8e4ad7867e2ac7d9943ac73ff0aac39b21fab287fcdaaa6aefba7680dc9a6c2bc93a63a8704a6097b51a5959dcca5781b63a5404610a4709bb6a46ad70ea23928b79fa1fb179ec1cd479e2854e49d6c43149d0fb1089b776b269aff82bc98b3bfd5987ca09b9804701595debbc49381e765927d812f8ea5022f8e565b6f8d44f64d8c49f58289ebadcc88c0f0ca878b2b4686b365898673f045847e490383511de182c5d60e82ac164c82a52fae825dd602825980d9801559427cd6ad03
  | 5, 3 => 0xfe31e2dcfdfac46bfddc18e5fdbb7285fb80f257fb186d94faf7c734f9b4d14ff89c62edf649f68af5f76117f333b5c6f18358eff100e450f0370f67efe49328ef211502ede85006ed53d943ed033c7becfc55ddec1085feeacebf92ea902df2ea688cbce850cb0ee7f1abcde7647d99e6c9eb73e4709df9e38b75d6e2bccf06e16d04f7e00cf3ffdffab633dd370ae2dcddcbf3dc020163dba6be08d9652b0ad7499829d7376358d6a43cb4d523cb02d4d09184d3e09163d3319ca1d3229a7cd32203add1ac53b3cfbd835ccd411603cbfe41dec956dd3ac7a14220c751959ec6097e28c52b3730c48378e5c455e448c305114ec2b26538c26a5805c0c324e6
  | 5, 4 => 0xffc03c01
  | 6, 0 => 0x47d8245d45eb01f843e31893428d03544243f0933f1826db3b1e5a1b36f89a4836c6fe85362339013511189234868e873414ebf132d3405c3216e1eb315e8b5630b117c62fe39c9c2f9e77af2f7dd14f2e6782202d2c60c42c4f21532bf9d69a2b2489912a5ec1b729bbdef928ff012d27b9bfe126a2e5b7264e27fc24daf21d2311a020221681752200a8ef1f16380d1e69702e1e50a10f1e2551cb1c27b8bd1b578f6c1b2ce8521b184b8119f4ff201708a925162a946a1495c9761463a74f13f52d3d13195c25129dfe4511bd14fd0f6af4200ebdb6db0e6dbea10caa1e850a8a4f0e092faa2e08669b7e055409fa04801f27019d2ee6002ac174001d64ce
  | 6, 1 => 0x78a547bc7863ae33770f4e3f7644e5a975ff193a7529471774cfc06a742a373f73571db571afabd17151443e712a8d656f92c96d6f367d346d5a53076c3d0aee6c0b39fc6b17bd386ad94e756aba946b69478eab68d6714f6612c5fe65d9036665871af3656abff2648bc13a6432baff62f7203662ecbb3b62c36fa260f1b98160d41ead60815a696029e0ea6011f9b35fb0335f5e2e0e305deb9c565c2e13b05b4f406c5ab570fb5aa3dacd58e6f25c58af978457f58c9057647bd9564c93565606e48855e50f0854b1cb1253d11bc953b9c923522a38b651c443dd515a3ada50ce08e54e4c7c6e4d9ba0ef4c6898454ad7f59e4a71bb224975830c47dfadaf
  | 6, 2 => 0xbce62531ba91efa4b9e3b15eb9ac9224b982c026b89736d7b7f6a156b762f0afb6ae09a1b53566ecb49b635db32f8d75b2b1ba1eb1dd415cb066581eaf59c7e4af19960badcb392cab95585aa7b7f99da575048ea2b1593da25fa3a0a15198b3a1454acb9fd341cf9f9ebb499f5f58909eb86ca49a8a2f95992ad461989ce8d794580ad7941bf3619398e024921eebfc906417778f9570a78f5b40ab8df8ce198d14c11b8c461a4b894af97988daa304887f5fa987d829ee87cc21bc87adece687104e6186b042d186981ddb863508a8858b4ca8856553c9850e3b13849006c082dce6947f162ddf7d809bfb7cfbddfb7cab4ef27bb3048f7b72526d78b3a66d
  | 6, 3 => 0xffae031bfe66fc6bfe213dd2fa9d9133fa7302c7f93d6d4cf7eebdabf51082ecf3c9e944f2c3a399f28583b0f1e8a254f16c2f4cf1063df3f0f4f725ef362d54edc02e78ed2257f0ecfb3426ec678715ec5232c0eba9b53bea70d81ce9a3dbc4e5db76aae5c07ab4e4568cdce4063d6fe2fca8e6e0ea08dede79b842de17f42adc94bc9bdc6c9a6ddba59b63d96ae784d8f0e129d8d3f1efd8534a6bd8205cf3d6950074d632fa80d2855e18d21f239cd1cf2b62cf3ca80cceef2316cd39c9f0cd02aab6cce2aacdca5afc2cca3a6bcec9ea7394c9b67325c9a622f1c2e94eaec203e708c1ba8ce1c12e99ffbeb7bba7
  | 7, 0 => 0xe39fa026d7376358c3e14ac6b762f0af9dcd98c69a98d019974979bd92b4184b8fd54a877f5dffb9412d52ea34b0cb8f258c480e21a8620b202fbf561f16380d1e29e5df0d59fc0a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x501c400850288018a62100314022008418a40084008801800510000000001000000008521080120209000080e20082192400000184040042080a100e2000001c2024121080000050808440e2006800440000018400a0051000000000282990400840188012203100008062006000c4000602880022031008180e200
  | 1 => 0x1882000002840000070802140e20064804400c53008018a051001440e2002080c4010031480192601003240a2006281c401003248010a031003240e2006290840041028801a242100000c81006280c4008500880192421001040e200091084000202880108601003240620064990400c42108018007100214c0200
  | 2 => 0x4110000182200002044000042880000c91000018a20000008400006008000084100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3010a04281080c1010204000
  | 5, 0 => 0x28047082c30295284c90d22284000e2c80c1e3408e083460b1424407
  | 5, 1 => 0x148888e10850153e5cf053274799225c795287079b0c68c982e20795
  | 5, 2 => 0x549948d2e54400261c6a6229c912100538346a13984c192a4188c68a
  | 5, 3 => 0x24b48181044e8158608043230897024441a2eac58c104c3052c00a0b
  | 5, 4 => 0x2244281602019104988881230b974e0898800391882e408af243d71b
  | 5, 5 => 0x201c2822c6c4a5308c7853e9430f243110c6458508005c58814c508d
  | 5, 6 => 0x3a6c1821e44d081e5da8822d03922c4ce882860b111c25998084c403
  | 5, 7 => 0x76310ba0a7dc974a3909f0a884386e610986c4911f1010d883e5cd11
  | 5, 8 => 0x3c
  | 6, 0 => 0x8620c17883c517850dec1806043d845cb8a83005082220b887ef86bd
  | 6, 1 => 0x302043e30b0c4280fa39784f4c088861e97311dec68b005087a6220f
  | 6, 2 => 0x8300c0a86f9f921a2a03d145cb8a7f1a2888e21f2c112208f7cf960a
  | 6, 3 => 0x7a286c03108898811e0459048c3d82f44177d05f178260c187b11f41
  | 6, 4 => 0x7f121418461f2c8460c188444c407c204183119ec51a623188a28c40
  | 6, 5 => 0x10f454210621c21ef4bbd11061987d00c4882f9e882f20b8824fcc18
  | 6, 6 => 0x2221ebe310a3c230f85187af6040151df0a8510940143e1988d22297
  | 6, 7 => 0x3028c173029617822051210fa00a8035ec122fa03e8062418
  | 7, 0 => 0xb972e60b972e5cc172e60b982e5cb97
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 7 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 6 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 63 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 63 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 144 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_144 : ∀ i, 144 ≤ i → i < 160 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_160 : ∀ i, 160 ≤ i → i < 176 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_176 : ∀ i, 176 ≤ i → i < 192 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_192 : ∀ i, 192 ≤ i → i < 208 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_208 : ∀ i, 208 ≤ i → i < 209 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 208 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 209 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 156 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 156 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_31

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

theorem low_55 : Lower dom_55 roots_55 goal_55 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f0, 16, 20)] (by decide +kernel) (by decide +kernel) low_51

theorem low_59 : Lower dom_59 roots_59 goal_59 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a, 16, 17)] (by decide +kernel) (by decide +kernel) low_58

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 16), (4, 12), (5, 13), (8, 12), (8, 24), (8, 40), (9, 13), (9, 41), (29, 13), (17, 16), (20, 16), (48, 16), (20, 28), (25, 24), (25, 57), (29, 28), (32, 40), (33, 41), (36, 44), (37, 45), (61, 45), (48, 56), (49, 57), (52, 60), (61, 57), (61, 60)]
def r1sG : List Nat := [0, 4, 5, 8, 8, 8, 9, 9, 29, 17, 20, 48, 20, 25, 25, 29, 32, 33, 36, 37, 61, 48, 49, 52, 61, 61]
def r2sG : List Nat := [16, 12, 13, 12, 24, 40, 13, 41, 13, 16, 16, 16, 28, 24, 57, 28, 40, 41, 44, 45, 45, 56, 57, 60, 57, 60]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [67333226762256]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 10
  | 5 => 135
  | 6 => 166
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe98767a4b16bd9a5a90e9f458b378a736f20ac4657356860363cd5941ca1ce6714bcad240b781e41
  | 5, 0 => 0x74c9f84573c98be371713c357155acef709091936ce30a536bc0c8c269f6d02467f26dc266ad73996621603a65b0464a64a15e5163ee96215e59b1f45c13bc965bbe557f59293a35550700464f08a7674e61a3284bad78c54a386d484961175947ddb5b647a8017347a73aa545816c3d43039db1426b12b74228ddd940fdbce53fab61433f00cc063a63ed50397743b036b114d83466969731953ae52f349eed2d75a4bc2c102ce22b755ee62b51cb6329dbd39c2974d06d2714e2b124cec29b21d164592156504e1ca8e44818ee1bb517fb30b614bd4b281130afbf10a49c600e47204e0d64d7280adc28b209a033d4040b4fa7023a421f015338f0003b8c98
  | 5, 1 => 0xec24d236ea02e7f1e8f844abe7fb4921e46e03c4e3e27e54e071bcb7e04a1a82dfd38485df8e139bdd2c997ddb948654da616c31d7b95473d4063ec3d1c1ca95d1bc72e2d168bb2bd1306887cf236acece97576fcd37041ac98e86a1c9027342c76aad48c32dc496c2ebcbbac2cce36ec240d00fbc6c2163bbbb9820ba7cbbbbb832bab1b722eeb7b414129bb362f1e0af9496e0ae95cdc0ad526f68ab7def33aaf8d4f2aa360d28a91586b6a8bd56f0a6988907a3607e9da309c78aa1d53963a12a3c9f9e9d4b659db7f1b39c40553699fbd4bb9745018f92bf431389c6920d891741377e4549697b398eac7a147d707906e0f77850e9d176a6b9957517cdda
  | 5, 2 => 0xfd49ac74fc4edf58fa86b4bbf75ea2e8f5f4ee65f2e4ae48f15e3fc4
  | 6, 0 => 0x704f405f7043915d70235e056ed843656cb46a0c6877815a6711cf2a6685bbcb648c8d7361c1332d5f3e9b10595dcf5f58b41099546d316053273b715097fb744e2ffb6d4d74c1dd4d41b4924c65983e4b03174749a76712499f19ae4607d76a449839e44441741443bc545e438ca30643008fa742e5c3df41b065994149bbcb40bda86c3bfb0706399ca66b3856de1834d6177a34871b09343d686b327c7d0432624a7831953ae52f9ed8a72efcc05d2ed2432c2d299f7e2baa3159270d52a325a9ce352229de4b21912f3c1bde044018b992351886e889163e719b1320f15a117827ee0b8b0e640afefb05083381dd04c36f20029e9db001fcf0900182928b
  | 6, 1 => 0xd21a5b9ed08be3a7cccfdab3cc003137c9f928a4c70ad184c164af82bffa9977bf6964e8be12207eb80761e7b79a6cebb70e598cb67a6c83b6446d66b5810d73b4e69fc1af7648c1af2a4383aeea3562ae1a988cad8e852dad526f68ac092051aaf972f6a9550c6ba91586b6a717dceaa6e0c42ea4dc2004a18e9830a05639b7a00c57339fbd8aa89f6683e59de712ce9c3dfc3399fbd4bb9816f00692a54065928b072690b5a53b9009e3f08e9d0f008e72be008d74c8a68cd8e3ec8c7e9ded8339e3cb82a134bc827b89de81357f028021adcc7f346c797e096c0c7d0dd7437bdf91897bc684d17aa3c0637a1ea62277e3282076ade485747577fd7445d9ac
  | 6, 2 => 0xff343c92fe6b3c8cfdda1512fd4e01b3fd3c3506fc35c778fbdcfa7dfb534a36fb439ac1f71871dff68c5e80f66afed4f4a6a8c5f3ab496ff24fe464f21735f1f1fa7d4df18ea2a4f0f73589ebdda1e5e9f311c7e8976192e822043fe7ad1545e72101e6e7146636e708ad03e702f0b4e68852d7e1c2782edff5a6efdf19718cdea8d90cdcd68a51d8b6a7a5d857ce59d614e71ed3798aa9
  | 7, 0 => 0xe8865fd0e3c1d732e335c3d3e054aec2dda09adcd3b21256c50133acc2be4c71a323d1d6938a29818cff9f0a7f4ea5b8788d02856921a5eb6888f6dc66c80b75390efd9136487f0130ead9672f8f293226460bbe1e3ea038
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccc0c0c0c3300330033003300c0c00000c0c00002222333322223333cccccccc00000003333000033330000c00cc00cc00cc00e222222222222222
  | 0, 1 => 0xccccccccc8c8c8cb30033003000300080808080808080833000033330000338844884488448847030030330300303c0c0c0c0c0c0c0c0033330000333300
  | 0, 2 => 0xcc000000cc000001111110011111100cccccccc8080808003300330033003388884444888844470303333303033338888000088880002222030322220303
  | 0, 3 => 0x44444444444444443030303030303030000cccc0000cccf030303330303033c8c8c8c8c8c8c8cb300330033033303000000000c0c0c0f333330033333300
  | 0, 4 => 0xccc0ccc0ccc0ccc0000000003033333c000c000c000c0011110000111100004444cccc4444cccc3030300030303000c000c000c000c03033303330333033
  | 0, 5 => 0x8888808088888083030300030303000888888cc888888ce222220022222200cc88cc88cc88cc8a200220022002200ccccccccccc0ccc3032303230323032
  | 0, 6 => 0x44444040444440422223232222232320000c0c00000c0c333333330000303000004444000044473003333330033330000cc000000cc00000030300000303
  | 0, 7 => 0xccccccccccccc0c333333333030000088880088888800880330033033303330c0c00000c0c000333330303333303088cc88cc88cc88cc022002200220022
  | 0, 8 => 0xc000c000c000c0003000300030003ccccccccc000c003333000030300000cccc0088cccc008b30033003300300088c888c888c888ca222232322222323
  | 0, 9 => 0xcccccccc000000cf33322223333222200cc00cc00c000c3333333300220022cccccccc00c000c0000222200002222cccccc00c0c0c003300330032003200
  | 0, 10 => 0xcccc00c0cccc00c001100110011001100cccccc00cccccc0000000033303338888cc888888cc8b33300333333003300cc000000cc0000000003300000033
  | 0, 11 => 0xccc8ccc8ccc8cccb333333033333330cc00c000cc00c0033333232333332324400440044004403333332233333322cccc8080cccc8083330000033300000
  | 0, 12 => 0xcc880000cc880003330303033303030cc008800cc008803333220033332200cc888888cc88888b333300033333000ccc0cc00ccc0cc03322330033223300
  | 0, 13 => 0x3320332033203320
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x61849340e189114061849041e0870d406304804060848b406185004062400840e18284406080804
  | 5, 0, 0 => 0x61848422a3c3820c3541820c0112870418021506083043ca1c10640014386127cea870c00f1d5060831c00a0c11b1a51411a1200ca87043849150e0849128a1cc17120141820c24b29504240145
  | 5, 0, 1 => 0x6083095aa0c309587541ab12a8ea820c006995520870900a0c128005141861244ea834e9401d50608f9e28a184803a654106120132830c10f1d51e0870900a08325006541820c90f2830c2519d5
  | 5, 0, 2 => 0xe0928028a0dd09225141863634ea830425cb8506083096ea1c3092275418612d8ea830c2423552a184803aa0c31212455a061200ea830c248b3506c848062a0c30500c1418612bcea83305d7005
  | 5, 0, 3 => 0x6084a428afc3860a01438234240287043800d57c0848028a0c1097a5143820034a2820c140195060889e28a0cc17127d41982e00f283042421450e0848078a1c709007543890050ea87041803b5
  | 5, 0, 4 => 0x660b8922a0c120011d41824a02328704140145060830908a083093e6562821200a28304b801457f1030900a0c31200d541c31200a2870508480506242143aa0c109825141820c2602830c7cf1d5
  | 5, 0, 5 => 0x7c184803aa0a20e120143820c2422870c0069d5061889e3aa0cc1712b141861210ea830c2424a5061848508a0c30922c141820c2522830c242315920830900a1c325007543829024028704382805
  | 5, 0, 6 => 0x9e0830900a0c32e007541862e242287043849f50e087003ca0e70922514382127ca2870400f1450e184843aa1c1061291438212026a83127ca1d50600f143aa0c309487566021200a2cb04240145
  | 5, 0, 7 => 0x6084aaaca08709006543820c48028330240555042401432a1c305007543824000a2830c5c4a450418480a8a0c106134d4182128ca2bf0e1849158a184803aa0e90901454197120282820c248995
  | 5, 0, 8 => 0xc491287543862400ea830425794506084ac28a0eb8900514186134cea8374140145
  | 6, 0, 0 => 0xdd060a0141820c2489d6066010612458003049d28050008309006541861200eb5606e81060a019f8704184806000c106128d41820c5c49f60608317007983820c3848060738109005183820c24014606084801a5180039c184915
  | 6, 0, 1 => 0x609386007981d90418480606184a500758007041849150608480287580150418480506601090051818212140146060ac06120180030c2489d506083090145819804184ac6000c10612bd41820c00f216000c10612b1400304ac4aa5
  | 6, 0, 2 => 0x6084b9005181820c2405b60e0a206120181ce0c2401d6001c109005143825618480606184801a7581820c5c49160608309011980031200a1d50768106120181ba041849f606e8106007981ab0c2401d6000c106363541824e1849f6
  | 6, 0, 3 => 0x6083003ced81ce0c5c48060770106120181821200f9460618484007581820c24024606083093e5181820c00f146060830900c580030418f9e506084803c5181820c2420060608b89005181820c2405060f381061201800704384805
  | 6, 0, 4 => 0xe0830900758398041848060608309720181d2042401460e08309006581820c48480606e8106124581820c2403360660309007581824e18491606184803b298186121401d606184803ac5818240240146060848028e181820d744806
  | 6, 0, 5 => 0x1c106003541980c5c48060608480545181820c2421d6000c10622794003041848450778106120180070c2401d50618909007581ba04240146001c1064a0141ba04184af6060938900518003741849150608309015581821200a476
  | 6, 0, 6 => 0x60af86120180030424f9450608309008580030400f1450609586127d8182561801e6000c309087541823624014606083201201818212008946000c106129143820c5c480606184803c75803e041848050608309225181862e2401d6
  | 6, 0, 7 => 0x7901061201800704182805521c106120181820c24fdb6060b186120180450418480506601065c0187870418480607881061201800304197005060b086120181ce041849f60738106007981861200f9d6060b006124581d204184806
  | 6, 0, 8 => 0xcc17120141820c24f9d606083003c758198041849f60618480547581820c24fa460660106007981820c2403060608365120183ba04184806060958612a983824e1848060660117120181ba0c2401d6069c309007581824e192806
  | 6, 0, 9 => 0x618480287581821200a5160609589005180030c24f9d5000c3003c754182ce184806060830901598186362401d6060830900ed81ce0418491606084a500518182cc18480606184802275818264184806000c1092251418256184916
  | 6, 0, 10 => 0x6c830900758182d0184806001c106127d4007041801e5060b006120181ba0c5c4806
  | 7, 0, 0 => 0x6e8106120181824e1848060608309007d81820c2401e606083171201800704184805000c309007541820c2401d60660106120181820c2428060738106120181820c2400d6000c109005141825618480606083094a01800304184915
  | 7, 0, 1 => 0x60830900518003041849f5000c106007941820c6c48060608309004581820c2402a6
  | 8, 0, 0 => 0x304184805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffe741b10e1f8e4254035fe3ffffc2003f0ff00dce2c075ae3c4
  | 0, 1 => 0xfffff1b108100c6204131fe107ed7f70f9395f9e725418e01ef8
  | 0, 2 => 0xc438400a01c38ffe2410ef1e07d578cef9f95ffd438c0353e3f9
  | 0, 3 => 0x29470ec636af903c03ff9f9507f7bdf1b10e3f90018be7f0fff8
  | 0, 4 => 0xe73d7f80062ffc420400a01c002bc73fc606af800183e3ff9f07
  | 0, 5 => 0xd638c13909500d7f8f1f50e3c0d6b8ff310e1c0ffff7fbde9706
  | 0, 6 => 0x290700b5ee3c6030001bff080601400ef1fe1ff00003e00300f9
  | 0, 7 => 0xffffc1bff9d00d6b8c10ef7eff181a803fcff06fffff1c4a0204
  | 0, 8 => 0x2305018630a01ffe2403f09d00febfc1310e100f7bdf1b5be3fd
  | 0, 9 => 0xffc201ffaffc43bc701bff0a04ffc70180a00c4fc2740310e1c0
  | 0, 10 => 0xff3fc18a51c033bc7bfc0076ffd6b8ff3ffff0738078000f0007
  | 0, 11 => 0xf7bdffbfcfffec438403feffc600000e3fafffcfe3fc1390f500
  | 0, 12 => 0xd438c039cf506c438703f0ffc0d6b8f13f0ff00e43d7e350e3f8
  | 0, 13 => 0x318e1fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff47bbfff1fea0240015f41eeffd0283e0fe11a727d3d5a41c4
  | 0, 1 => 0xfff47bbffd1ee0600513e0f0105693f168390a0a7245381f0fef
  | 0, 2 => 0xf83c042a5be3bffd0790000e0151500aa9f91ee50100014340a0
  | 0, 3 => 0xa96f8ed636eb107c07ba9c914ef7b473bffffff000b847ffffff
  | 0, 4 => 0xfffc7f8002f5fa72453aa0be11afefffd636eb158d82c29c9f4f
  | 0, 5 => 0x56105129c914e56907115a41c4fffc7f95a41c4fffc7fa9c914e
  | 0, 6 => 0xa92f86d5e41ce070053bff41ee01400abfff1fe07c07b80300a0
  | 0, 7 => 0xfffffffffd0a05010000002e11581b847fcff5f5693f14000000
  | 0, 8 => 0xe01fff47bbe0d000f83f847fff1fe56907115b41e4
  | 0, 9 => 0xffd0283faffd50000003ff40a0ffd02801a01c4fff47bbffd1ee
  | 0, 10 => 0xf83f844000e0107c3fbc002e1157d07bbe0fe110003804000000
  | 0, 11 => 0xfffc7fbffffffff3c57bfeffdfa96c0ebfffffffe3fd57e0f010
  | 0, 12 => 0xf83c043fcf15efebc753faffd5febc753fcff5ffffc7fbfff1fe
  | 0, 13 => 0x3fff1fe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 105 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 105 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 105 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 105 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 2
  | 5 => 162
  | 6 => 217
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x2487519023d65f1f
  | 5, 0 => 0x54a84f8e53f2c2704f1753014de4a8a649121c5048ea810c45c26f39459640de450a2d7f448d24da4479b11143e6417641ca2d21412590833fc20c153ea21b4e3c9d8fd83a989feb3a053c9838c2d55938a1b82a3896f2ff36fb77fa35f642203421be623205a81930eb165430ead967306431562ed5ee352ed2432c2c68d2432baa31592b9065ce27e501d424b55885247011e324249e0a23678f5e22db7bff2282492b2011ff711e97c68d1e3ea0381dfb0b3b1d64ec731b9ad06b1a25aac718ba632d18480f73147a7c80117827ee112719b6110118ca0e95534a0d0cf1770b7424a10b4ed20c0a105bd409844875073e126e046e9c00011831a0002f9312
  | 5, 1 => 0xbac3795eba1286edb79335e5b6563a13b5975e3cb3cfd5fab3128a63b2867704b102a410b0050414af35e628ae56697bacf3beb0acd19f27ab225252aae22c1fa9a98d54a78d0686a50cae9ea4353d8fa12e98c4a06cb29b9fc9821d9d58cae59a8df0989a69739a9854274096b8ee309009e3f08f7783e98d74c8a68ac4c3dd89941c0787dcf9e28485e9ff80ae505c801309e47f81ee867f4ea5b87db26dec7bd9710d79a7d137788d0285771a58de7569becd74b91d227449085c70fddbb070d14beb6f4fbdbe6f4395556a0adc70659d3459654f8661653667d862dc01df615339ac5de458645d9b48db5c13e6b259b14e0359148f9357395e0954b7c8df
  | 5, 2 => 0xffaad520fceafbbcfb19ee34f7a72d32f4bd2fc7f4bc1a41f4ba5e77f09bc323ef45a989ef18e3f6ed8f5369ec30d88be61dbf77e4509285e3c1d732e335c3d3deb20695d82a5e5ed5323613d4e63ca0d2b01556d10a0a73d0d20906d08be3a7d045f5a7c26e32b6c1e21f57c17c4874c14fee51c04a595dbf0432a7be12207ebc20f7bdbc0d70ab
  | 6, 0 => 0x54a275ab524699ac523d81b051b16e515060bce14ecd458b4e47719d4cd6c34a4c9261e14c06e7864b29f2c94a9ddf6a4a0bfdc8494068f6473ecbde4637ada745ab9a48444e756c44460e5c44099ede43e2c35c437d8b7f42871327419231bb412fc6e540a3b386405e499e3b801f05393df5b33848117737bbfe183537f89933054d3b327939dc31a0703c31368a2d2ec86fcd2e2278742c9b71eb2af4f3c3256e45e7241d2fd82329fa6321232dd12100ebab1fd043d51ddbc15e1a81b71a195f7430145aaf3b124c7d47121598db0f85a7b30ef334200d14f4620ad37b0108f8b390074fa9fd0599323205304ddc018aaa500112603d0047043e00006513
  | 6, 1 => 0x9ff788ff9f9677639ed5c8239ad404d6995ce72299574d2198cb39c29852f4fe97d046989744333994a4f833938a29819360afdc92bc0a0791ef97289132a1138f6e5e9c8e58c91a8cba4ab68b84ec7a8b7f2d768b14505d8af9579589e25af2881a756a85a6bbcf857113ac8230371781d6f8c0817645f380e0495580b476ad802e4f707f6599de7e8667e47dffc10e7d1812c87c198fe07bac8feb7b80e0d179bff56a794d8385778349ad761bee36744bcd4e72c4da7d6e66862c6d8216416c68815369393e0e6921a5eb68c5b77067f91058674d25b66651368a653667d85ee01e1c5e540abd5dcf7d955c2c0a365b9ff6d75842d63c56955d3e559928b0
  | 6, 2 => 0xeb0c2bfdeaf3f0adeaadceb4e8865fd0e6a9fc4be6804f56e66f4d47e5537acfe4f948cde4c76770e4509285e0a604e7e02f146adff51e1cdf4e441ede767e47dd59c1a7dc3232c3db02d8fadab5d8dfda226944d8d4ca31d7f91da1d5fe33e3d5faf238d5b63666d3d41627d24d0f9ed0da2292cd133ccacc3269eecb54b5a7cab9a254c85e8718c7d0788ec7a5af52c5ba9f02c1ca31ebc17980f9c13e1e8cc0e48d2fc0ca2c5ebdedfb5ebd3c0fb6b8be70f9b6ac893fb61bbbcbb4d3ee5bb447dafcb3a11441b2b79cd3b061d295ada26761abd57362ab5134f3a8c1066ea6821376a66dc3a1a5e25b97a4d17b18a44567b9a3491945a323d1d6a0ffbe86
  | 6, 3 => 0xff18b6cdfdf10938fc46faf1fc3f9204fbf13dc3fb7e49c5fad67edcfa6ceca2f908b37af7b8d8bcf6b9c127f64c7153f62dadc8f34c98b7f2500e80f22bfdbbf204cb47f10fecfaf0f135e9f09884d1ef50b761ee3f4a8eee343dd0edca5036ed5c34ea
  | 7, 0 => 0xcc9e836fc7ac3e4dc57e2f84c2a4578bb9bca21db479dde1782e51cd653667d8433ec2911acbddc71944d73e
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x68004402110388060864900b14c020100000008000184040024080b240e2010100c402002104058005100c00c520140900402c53108040c051008280e201429084021230080400608813000e20164814402000000060064900b04c020100000006c930080404071008180e2012088040200000009800310080000000
  | 1 => 0x314404004288080041101001902020020040400608808008110100004202000384040020080800c010100188202000284040064880b24c8201648044020013040592031008080a201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x802803820071c734c2ca0072472021c20070061440c2081
  | 5, 1 => 0xcc0150000001cc3475001c90024c048008701109028f082
  | 5, 2 => 0x2870044003972022821cd60729758000748d40d
  | 5, 3 => 0x1c01c008735104778074700000009c6c108059a64000d
  | 5, 4 => 0x90400208a00708709a14400790009d8e286045c69e08709f
  | 5, 5 => 0x1d5
  | 6, 0 => 0xada6a80aaaa9a0a0000809e60162800261c0002087942087
  | 6, 1 => 0x28a0801ca08002dada0290ab6800ab99ab28ada1ca5ab6ab
  | 6, 2 => 0x982a071eaa259ca1ca6a81e80aba82a8228a000b82000aa5
  | 6, 3 => 0xbcaa8702b6a6ada69a98a2a60260aaa870821e89a8a4a1e8
  | 6, 4 => 0x9eeaa60ab01a0875801caac21cac471edb02687c001c7aca
  | 6, 5 => 0x82ae6ba60809876af02a028580a821eac87ab1a280aa1e8
  | 6, 6 => 0x70a802698a03202b69ac079c702fa02282029
  | 7, 0 => 0xa28a28a28a28a28a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 4 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 7 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 3 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 4 => checkCutEntry dom_28 roots_28 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 135 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 135 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 166 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 166 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 1 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 8) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505050505050, 8, 12)] (by decide +kernel) (by decide +kernel) low_58

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 16), (2, 18), (4, 12), (5, 13), (6, 22), (8, 12), (8, 24), (8, 40), (9, 13), (9, 41), (10, 26), (14, 12), (15, 13), (29, 13), (14, 30), (17, 16), (20, 16), (48, 16), (19, 18), (20, 22), (20, 28), (23, 22), (25, 24), (25, 57), (27, 26), (29, 28), (31, 30), (32, 40), (33, 41), (34, 50), (36, 44), (37, 45), (38, 54), (42, 40), (43, 41), (42, 58), (46, 44), (47, 45), (61, 45), (46, 62), (48, 50), (48, 56), (49, 57), (51, 50), (52, 54), (52, 60), (55, 54), (59, 57), (61, 57), (59, 58), (61, 60), (63, 62)]
def r1sG : List Nat := [0, 2, 4, 5, 6, 8, 8, 8, 9, 9, 10, 14, 15, 29, 14, 17, 20, 48, 19, 20, 20, 23, 25, 25, 27, 29, 31, 32, 33, 34, 36, 37, 38, 42, 43, 42, 46, 47, 61, 46, 48, 48, 49, 51, 52, 52, 55, 59, 61, 59, 61, 63]
def r2sG : List Nat := [16, 18, 12, 13, 22, 12, 24, 40, 13, 41, 26, 12, 13, 13, 30, 16, 16, 16, 18, 22, 28, 22, 24, 57, 26, 28, 30, 40, 41, 50, 44, 45, 54, 40, 41, 58, 44, 45, 45, 62, 50, 56, 57, 50, 54, 60, 54, 57, 57, 58, 60, 62]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [69540873506832]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 6
  | 5 => 117
  | 6 => 604
  | 7 => 840
  | 8 => 239
  | 9 => 22
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xded1ede37293ed876910507d5819187c45217bd8408259e1
  | 5, 0 => 0x8df4313d8acc4db5877a37bc81d50bc881c1ca998171ffe38147f500808e717e7e0792847cc0814b7cba138a7bc94193722ad6a36eb559ac6b4248ab6b1ee39d68d9927d6887ef5a683d8c5266e138f7664d586759fd3a0158f3b09256dd3c28564488b756299ab25509a31753e42ac252325f464d758f634482e25343bdf7fa3c40202d3b2a3e323a9d276a39c506d635fd8d8e35cbde2a2f85125b2f56f8f12d4f6cbd2ae4b1c32aacc60f29bc40ce28da2c2a27931af1270a93a125bf7e59223cdd7220e99c0a202215df200a3510193dbff3139c2518124f6a36117d6296110a94670febeda40f5ed6dc09bccc1804ef4dbf0498817f04263c2c01c910ef
  | 5, 1 => 0xfd033ebdfc7627f5f8c59417f8387d4ff7be53b1f6874ecaf4e3c551f1d83297f1ce14c3ec2b4dceeb4a9340e8777041e683e152e6410a1de4993f89e34dcb53e18f9e2fe1651b39de709c6ddbbdc3fcdb920fdcd95f677ad86ddda3ce250552cd8c2239cbb5bf4bc436f055c3f4deb0c3e2c006c10698f7babe874aba317082b3944dbfb37b7cd6b0fa111fae2116ecacbc6679abc083b9a80c07b4a7ff48c8a3c80a80a3c2f972a2915eb99fb65ef79d729dd19cb592529bdd44af9b3868059732bb2096fabd5f9629927695e904638e771b03
  | 6, 0 => 0x1c5b2dd11c4018e91baba1de1b30e09c1af56c211aeffb091ad283bf1ad12a751ac4dbb51a89bcee1a23d4d41965b9dd18e4060618ca9ebe18733de417a31fb21683483e1624abf315d1b20a15889efd156a3d5a14fee27014adea361313815512fef6fd129be2c4124076c4121565aa1114fcba10af4c531095c2c30f8982d00f5d3dff0f2143400eb78e3c0e4271970e3f2e9c0e357e980e22ae350df452a80d146ec00b9d023a0b1419d90a5289330963094b0942b701093a3a9708bc395808a2c07207a1dfe407657b7406d3a3b1064e9e7c06232b44056f3782053e112603f082e203eb4c590354debc02f10cec0246525d01a07846018e002300d8e5c5
  | 6, 1 => 0x365996c2351ea90434af1a1333ebb7d433049af532e4fd4632a1713b320252802f299ce72eaffbf42da90d972d15f4f82cedbef72ce91d332c9eb2712be72f192b6d59802b325d542b209c402b024d842a27da5129baa9c4290f0ba8289ee26727879a0d26ff986526576bdd25a8575125a3906224d47ad724d00ac8249b79c924741607244f0f8e2416786f237cc9602369c365235657a622c3483722b128ff228c747b228236272235fa1d21fc9b2d21dc168d21982a82218fa84c217163b720d3e93f20accd4d20765c6320366b61202215df200229dc1fca93a61fbbdbcd1f4206341f0f08451f0843791edd38f31e06cafd1df84f771d353b931cb58afa
  | 6, 2 => 0x53f5ff4253de15c253d8b69453d4deda5302a98252cb872d52b5aff852667f87523340df51e93d2751d0477051bee76f5108d17e5083e60f50221f40500ed04d4fb74de34f2f90114e7dedf44e3e94ef4ccdf8da4c463b694ac5524f4a9b5078497e066349149a1f4783b35b477b1f0a4638327446175dfc45f7fc1c4577f8a84562475543857f514341707443143ea740f007ad40ea3ff840c4d8793fc476753f623c733e914e3c3e58b3043e56891c3d658db03d5352743d2c94143cb25d073c5f4a453c423e9a3bd98a393ba98b293b9bafcf3b931d713b7415ff3b6c5d693b2a3e323a9d276a3a89a1533a6ea589380ac510375cc4ee37471223373e2dd7
  | 6, 3 => 0x6d47fe956d14861f6cdf3a2e6cd8974c6cce59586cbb87f06c6ae0f66c01cf2e6c000f996bb6b9026b8384d36a1490fb6a0153b269e98a2a699a5ebc698824d26974664d68e217c768c106546886e423682c5d576726cd0b66acf7726653eca765c7f1e165a9a1c66549feac64b86675636c94f6636058906305fb6762c6033a628562b16205b40d61a039b7612e440560edc0135e91d2d35e04f39f5d8cbd465d3301ae5c96f4b85c0d382b5baa71505b3ab9305ada0ff25ab50d465a5c0a2459aa387f5982b3125970697e58c03340582b81b657dbdf27577cf31b576cc6aa5719191056c7d03b55e3f0b255c1dbb955909c5b5489b451545c6df1541a5c1e
  | 6, 4 => 0x88ef6c2988272ad88825b57d86e6ffce8665b59d862144cc85b7745c859fa3f7853c1bd2848e5569847b5ba083f6bf2283d761aa8384cbfa82d7a04382c9835582435b5282319324821a94c481b4b7bb81817d578114957380d5a41f809d6a77809abfda7ff33fb47f5540ab7f1707227f0ec4f07e72b7fa7de8fb6d7c5fbfd17c2cfebf7b9f722d7b8e94e87b4c916d78cb254c769e8b9d7603a2dd75d7d15575d46a7d75be51af74e368c574c305bb7452eaad73e453af7397e2387343c1e172a5f54a7260997b71e8dacb71d95e1171d382b371ad1b1a70d698357048e480701d61636fe6d7376fa6a9096f809b456e9320376e3267a36df657c86db210f3
  | 6, 5 => 0xa1e865ada1a66431a1705fa5a0d68a46a0c138d2a0950cad9f9672f49f8e79029eac623c9db8a1379d8eef8d9d2e0ce39c98dfa09b5bad729ae2c51d9ad3409b9a7039299a0f421b99d661ec99d3d4bd99ad7718999f84f89950661798f9503198940abd984e7fbf97ed52de979a14f197886f1897401fbc96e3ff0096e3c84d96b975f6965f139194a1caa8942434b29386195e92ac67d092a9265c92258508922168eb91446c348fd8dc358faaf5918eecf26f8ec463908e6f71098e5f32838e3ff3ea8dfe2b848d20a1288c88f5dc8c864e638c846d618c746e238c30c82a8bb502af8a4259388a0d651289f32ab689d009e78963d3fc8927fbe489191e2e
  | 6, 6 => 0xc0f7124ec0670c18bf3269c2bee687b0bee5e436bec469ecbe934390be8d16c7bdace158bc691f45bc55608fbc4fe7f5bc463f56bb85995bbb7c7dd3bafdb843baf523f2ba8f2145ba7faa68b9333891b903f315b81c88c8b7c202e6b78cb271b6ff9ba9b651769fb6048e7ab54fe9b4b3bf392db397c863b38a07c4b37d4331b3755a18b2f124abb26515f1b20b5324b2012a25b166a8a1b045c333aebde5ffae6211a5ad7a8467ad58e810ac72bf77ab84cf48ab3bb61eab2c5829ab23472daa6373c2a97eed26a947c278a945e312a8869e7da8811415a8319cf6a7fed1d9a720b980a65626c8a6380de3a5f83be0a5820b2ea4e0dc78a3a17bd7a2ff1743
  | 6, 7 => 0xda5c8c4cda48644bda157b7bd9a47bd8d976bb91d95f677ad953f3f2d933dac3d8b23254d86803b2d800b28ad7ef39cad6a89e23d6400822d612bee9d5d9407bd5954b53d51a3e9fd41a0e1fd408a62dd3e1a54ed32a447ad26a8cbdd1c8704ed17f2f3ad0f8521cd0b832a8d09df84cd044f370d0306569ce459a2bce364cb6cd2f9a87ccfcb7facc6241f2cc4a718dcbe8e3c4cba60c8fcba49ca0cb6af5f2cb073168cb0537afcad21ec8caacd43fca1fe0aac9f06c15c8ebbbf5c8dc60bac8b2cdc5c85f8551c84c6199c8192526c7f6f96fc777e09fc7581aaac6f4a0a1c6458c15c5c9836dc5c1d4b8c5134820c38a9c63c2df91dac24a3fc3c18bd8c7
  | 6, 8 => 0xf4c3d94ef3e733c5f3bf0e88f2fdb397f288c9d8f24decf9f22f978ef1ecbce2f1e11254f1e023fcf1630055f1029d72ef211094ee23d08bece2db79ecc4f2ccebfbf005eb7e3a82eaf3fcc5ea9fda6bea85aee9ea7042fcea408428e9fd83f1e9c13ef8e9519b0ce918fe3ee8fd41dfe62b5752e56cedafe55c3af9e4be908be475ceaae463705ee369a5a5e2c3b4e5e291c940e22f5e94e219abc9e1db2a67e0e26909e0addab3e07c3e5be05ad9f2e02a9d1bdff142aadf88a49adefd2283deb45f66de512344de256927de253d32dd9d7fc1dd8e95e3dd6eb54add0229badceb8e52dca81a58dc94cb65dc6779cfdc1ad599db64790ddb1ae890dae4dab6
  | 6, 9 => 0xfff15887ff7b3cefff2f0797feab503afcdab1bbfcb22978fbe3fa4cfb0f9e05fa1a0ae3f9dbea3df9973a58f950879af919a8dff8b620baf83cb41af81d3da1f7f8df4ef7dc57a7f700e61ef69dc5fff692c197f66f96d9f66ca160f5f7b50ef5df8a98f597ebf5f52ebca3f50cdf3b
  | 7, 0 => 0x121cb0261205328f1194261f1182c6e91149fa7a111ae5d61100bba210d730f710b01479103915951002172d0fad36060f250b2c0eeac9300edc4daa0ed51c0e0e7fee610e69f5e10dfac10d0ddee6bb0daeef0b0d2ba0550d2168a50c7d955a0c20b9970c1de1fe0c0e0fa50bab8a350b7770420b1419d90b0d59c30ab1ebd10a49c2db09d91879097d960708a8fb0e0844e74c0812e9d208028ac806fbab2606d33f740682030e06232b4405e80c12059b6dd30573298d056af0ba0567fa51050cdc2204ec2fca046d45eb04186bdd03f082e2034aa84a02db817802d338cd02c57eb2029a3e0501e36a0e01e3068e019f51af01782383015055d400bd3d0b
  | 7, 1 => 0x26bbad50269d048526144d3625897d4e23e95a4623bec9d023b78f48239a85c1233bab09232fdfb722f2103122c998b722a61a2122a39c5a2299004d22340de721dc168d21701c6820fb4f13202d96912016bee3200229dc1fc868e91fb5a0c21fa9b9161f78d0de1efed4301ea89fbe1ea65d111e85d81f1dd645d51dc7c5df1ce29ce51cc1c7601ca1fc5c1b9f5cc01b5aa7ce1b3609e11af56c211adb9ef91aa0a2381a9b0e7a1a76b50e1a141c8519d3606618ac6e25185ae160168962f116749e4c1633e504162a364915b8d2ee1599514b1585bdc915626a95148feb9a147387c813c54b9e13b13c8e138eec7e12d7e57c128e86e21255565b12489638
  | 7, 2 => 0x3cb7623b3c83a7e03c2cd2ad3b9f59253b5dde5d3b26de2b3b1437703aca73853a2919be39eff2443952aa08393fefff391f6c3e388497033872f208380f69e337cb81f9378dad9c375c328c37424769373e2dd7370cca2136fc6878358231293467661333e11100337fa1c6334d54c0331102a832d4864e32c2068732b0148932696021322057b63214bfa6320f02f831bdaf9d318e383a3146060b30a94148304e44793044b9102fedd83d2fea989c2fcf65772fc8ffc52fc5b03b2fc1b40a2f299ce72eee49e82ed106232e4758f72e19d2062d9bba682d48cd4d2cc6b4a22bb7e6892bb261b42a6f218f2920d6ee290c4662284126582773e4862707435d
  | 7, 3 => 0x532862f05302a98252e0693b52b235145288c9f252131f6c51fb152a51e93d2751b94a6150e8874550b9f53e506f73194fb750c94ebdb7684e94ed784d5d034a4d194e6b4ccdf8da4bd9cfc74b651cec4b550f714b17c2144afc9a304ae809a44ad286cc4aacdde349cc1a8349a0cb7149995ee149534563490997204828eedb4822f11947be97904753716346dacf1f45da715345b5059c4591ff1b4576490344f0fb4f44c7fb01447f5f9c4460ebc443f6d54542dd4d49417c5d42417ae7e741588a4440bcbb6b40a1669c400c1e223fc476753fbdbece3f96f1e83f81ca303f4bef103ed09b7a3e8136503e4848ff3e26d9273e0ae8303df657a43d6e9847
  | 7, 4 => 0x64818a9363fffdde63b72ebb63464687632a33a462bc2e5c62adb27b629b157c628562b1627d29de61e76f2761ac3cee61a039b761959ca06186cf606174771e608375a0605cf9925fa528d25ef9c0785ef83f6a5e7afffb5e4f53365dfc82eb5dc4fbd95da496675cd503df5c8727fb5c6f0df45bc475985ba927685b60eb4b5af814a75a64f0cb5a4eb54a5a486b3759b0e45a599d23675917121358cc699658305ca057f82ab457a6a01357362f885710d06857106ce856dbcf0a56ac9100563b9aa756337c8455eaa365558b77de55784b9c5543a06754f9acdd54f26f8a5488d842544d5c365445236353c86a0553ae9375537f76e6536b4792533d603a
  | 7, 5 => 0x78ec302a7869087e780e15a177c666a77797c3bd77540ede77500965771b590176f1fb2d768ba3d0764e172f7647eb12763327937628d29f7603a2dd75c905bf75b76f1575a42d477599177e7490c7ba7452eaad73c434f5737778e672a5fc7c7251af6371faf0d1717d774a712455ae71012653704a4f11703431b16fa7339d6ef0f18c6e89a2ed6e7408676d4c1e466d1b550a6ccddb9f6cacc3ea6bfb0bf96bb6c94b6bab9a0f6b8826616ad542766a625cde69d0757469b46fdc6986998d6977216c6937bffb6936857068b27b476767de4a671b739666c18c7966606e5866484c3065e93dc065dd7ad365c7f1e1655a28e4655258d664b7656c64a1620b
  | 7, 6 => 0x8d227ba88cbb13f68c89107e8bb2b8e58b90331e8b5cebb78aa19fc7899828d6898597d38952d79488b87acb87a7c0b987499d308667888c863b8cb8862c97c6860daed985f6bca685721f6a85695839855a7e3085437c8084f3169584e9fccf84c3ff62847b5ba08467946f845c63d2840206a983e615b2839659658352a486832e757682d742e7829f101482930f558269d3db81fde21281f9f34981eb355180d3e75480ad4d147fca39d47f9abe7f7f1dbf9e7f1a8fd67f1707227ef423fe7eed37017e9e811e7e7b7a9d7e37c5be7e0700227d6f894a7ccc37567c7e1f537c22fff67b5ee8917ac94e767a73213a7a06cd1a79ef6f1079bc3e82795b686a
  | 7, 7 => 0x9edb2a369e983b039de0fd1e9d97ea119d185a189cebfdea9caed7489caaf3c29c80d7bd9c649e1b9c18e74f9b972dfd9b5bb1f19b53791e9a82cc2d9a799d4d9a2a447c9a24b0be99d170c599bb987e99b00c5c998e521e996c106f995d02aa9946751499243b9f97fd6b5a976c89139728c2da96e3c84d95e9fdcf95afff05955a7cc09445b5549407d0e093d99bcc93c41c01936aade593593a8c93384e8a9323bdfe92f9ae4292cbedfb91ffdd079180cfe59172545f9119064190f2ef9690f25fd99033b524900d98038fc876348fb464b68f96ee148f7bf8f38f6f7fe28eaae5848e7124918e6f71098e6b60fe8e61c71e8e42f68a8db1fd5d8d95a0e9
  | 7, 8 => 0xb0e0351cb08bd20bb045c333b03d8a60b0316723afb5dacfafae9a9daf96e521af822155aee5e214aeba08ffae8e3c58ae44786dad81abe0ad1d08aaacb391a9ac52e601abd91068ab3644beaaf732baaadb85f3aab8de38aab832bfaaae7d83aa939139aa67c1edaa4263d7a9b63e9ca9925c3da927f774a91c9a54a898adeca8923cbda7e1d616a7df1306a76b4f4da75d83e9a72e4336a6b98814a69d391fa6081633a5eb0311a4d36ceca4d35194a4c4d60ea46a78e5a4232d48a406231da3f21939a28a69a4a26f432ea261a1cea23614c8a2066a62a1c22db6a13bd84ba0f982e0a0ba2447a05bb1f0a05ae948a004ef189fc13a399f643e339f31eb71
  | 7, 9 => 0xc157bd32c1465de8c120441dc0ed612bc0baaddec0b58cbbc0aa5d7fbff60ab6bf8fc338bf32e610bec469ecbe652655be620e8cbe29aebcbdfad6fbbddfe1a1bdad5056bd5c6ceabcf80b4bbcd3a035bcc3dd08bc55608fbbebe30abbc665e7bba2f3c3bb7be6e9bad4b0d3ba90fbf4ba6bf53cba3a7919b9cec865b9bd62d6b9aee750b9a9fe89b9720104b91637dcb8f3b578b88f46ecb7f96484b758a4ccb6f07ba4b6deff47b5ff4747b59bbf22b57ac8adb4d88d36b4d28f2cb4b27f72b46a87eeb464d06fb4576ebcb44f35e9b44ea222b4122ae2b341a868b320141eb3129c5ab3119898b2e58378b2a359d7b2466a4cb20b5324b15730a6b0e89d2f
  | 7, 10 => 0xd65829b5d6400822d637cf4fd61a4d78d5f72ec6d5f30c2ed57f7a4cd51a3e9fd4cd42abd4861306d44c5213d4468e80d430d163d3cd493ed3cbe778d3a8e0f7d313bffed2f50777d2d200f6d2467e2cd176bfb4d14e2148d0e6e6dccfd87aa8cfc63844ce95b829ce5414dace1a48aacdc8ba32cd9ff25ccd230e3dcd1c0494cd03e566ccc52a17cc7a28d9cc42b60ecc2a050dcb9dc8a2cae95889ca17292dca011952c928a34fc9026870c8f98b0cc8cea817c8c9026fc82a4e78c803b939c7e3d975c7946106c7581aaac72fa268c7118b50c6af14d6c6a09950c53bdf28c4f17c22c4cf5180c46e9559c3e97801c3e22da4c3a26885c33155b1c1d9b175
  | 7, 11 => 0xeace13c6eabefb5eea6c0015ea698b8ee935373ae91ae2a5e8d36004e8b9e12ee818f2fae7a1d2c5e79d5b38e71705cde6341ff9e62b425de617c15fe5dd2317e59d0d2be57251bae54b2a26e507941ee4c28beae4a63fcce38f2d78e355c158e2d452cfe2cbffe1e2128133e1fdf0a7e1d5d790e11162d4e0b9caaae08a5211e054cacfe02d5405e00571fedf739b43df38302cdefd89bbde29ad41dde39c4edd9fe76fdd6058dbdd4aeceedc47429bdc14de50dc054a56dbace4cedb95469fdb94eee6db8b2c87db448d0ada50817dd9a39fc9d9137c0cd8c3bfbfd897389ed8326b5dd8316a54d81b66f3d7db0a89d7d7b214d7c698f7d74d81e1d6a543cf
  | 7, 12 => 0xfcbd4b15fcaa14ddfc8be407fc8aea43fc24ab7bfc12686bfbf39ec3fb835accfb797b61fb155584faf96fb8f99310e1f990510ef9502422f919a8dff8b620baf8810711f85b0967f7c46fa3f7b5f41df768559bf760f6a9f75b3d8ef65316f9f643883df6144ec5f60c94a5f55d4ed7f5325572f52ebca3f520fc4ff4ee8542f4037259f36d449cf2b10a64f2a7dc72f288c9d8f2809105f1ecbce2f1e56bfbf1649c4df1630055f1594b19f0c49457f0b6b375efa703a7ef0000a9eef7c7d6ee8ca3acee73db6eee213bcaed62bae4ecf958ccec99ef6dec452a34ec2b23eaebc63093eb8f5511eb7e1f2aeb69f210eb4ba032eb49207aeb00fb13ead54e4e
  | 7, 13 => 0xfff63976ffc10572ff9b1b81ff2fa3bdff1f3eceff0a3806fea4321afdbc5e20
  | 8, 0 => 0x49dfd619480017ee47c656fb47c0936842a809fe412582f03fbcbaf63d9f9c853d88f5423d7b1e3a3ce7d84a3cc117773c79d3023b5dde5d3b4067bb3a2919be3a1a9e3838495668375c328c33513a603265f79930ecf62730b17a1b30a941482ff1212a2fcf65772de5fa242d2b64b72ad2a9b427ded55727c93ad124c639ab24ba3ed623b78f4820bd10b42070a6001d0c61251c7f660e1c1160c61c02e4e51ae5543519b22bfc184d71d417802805167506e1147387c8108a262d106602d20f88aeee0ecd7e060e9187990d4c5b2b0d359d660cc079fc0c041eab0ae68dfb0970372307f0d02406d33f74046cf47e0451cc9a0402104d0193adbd011dc737
  | 8, 1 => 0x824ebd768158eba38128f3f37dc3c7c37cf79aef7b7c8fb07ac297f57ab7278679ff8fe979fc07f678e4f5a2779b444e770282c0764d3db576374ac775aa92f973a4843a73793d24724ff73c712a2db96e3ca8b56d16df326c96dad26bfb0bf96bf88c416bf2d3266ad542766986998d6952e2d9690b0d3968d753bf6608c413652e42d26430b85d6271ccbe61ede0566131850560c081b76013f4555f40357b5ebd6c475e4f53365e471a635b8b47325b1760205a9a33625a910ab55a0f56b158871ddb53fc1e2653cecfb753ad13b6537f76e65310cae852b2351452377d0751529dc45111b38450c1bb7d4f05316f4cae6cf64c8d80f44b550f714ac786c9
  | 8, 2 => 0xcedaf033ceca0d03ce63f497cdc8ba32cad7f953ca8c625dca1e5d15c9ad816cc98e47ffc82a4e78c7bf284bc77d5d96c6579413c634e73dc563420fc4cca2acc492f2f4c4628c2dbebd2cbbbe769f18be620e8cbd95ab3dbb389c78b9a45e1db981579cb8f04debb7f96484b25ec8e9b0bd8805b0b62913b0b06ff8b0316723afabcd08aab832bfa8fc3611a64e8b36a5ef21d7a59a5c9ea42a80b8a3bebdf8a304b735a04f7c219b67b39d9738ceb896f519d99613053594ea2150923c767591ffdd0791869cbe911bcb6190c13cd390970119907613238ed4acb68e6f71098d452c7b861a5c8185cf5b43857f377784fccbd183b31a7d836cb1a6824f20f6
  | 8, 3 => 0xff0a3806fee73185feceb7ccfc327fb3fabb6945f8ec2452f8437cc5f8037aa5f7d668baf77c0b91f7601a9af63e7977f46969daf28c5bebed6973f8ed36436aec663512ebf3dd49ebeba476eb406b8feace13c6e9f6ba3be9b88a37e9a376e3e9430aa7e91e322fe892c0b4e50d18f3e3c453f9e2760958e1c02f6ee03fa7b4e010dfbadae1e332d982c8fbd7fdd228d7fb8f7bd7a6873cd753c3f4d6a4388cd6363344d5f72ec6d51a3e9fd4f48f2ad3d6fe7ad23eabb7d118e234
  | 9, 0 => 0xf61649e1e92497e1d43a869fc68acfd0c43bc065c02871deb158ad0fb03b1c5fa42346309437159c8ff96af68f8b65ae8d2c30e48302b3d677cbd1823e51fe3b3d084ce73ba45360242a74e0196926bf17a485a0167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffccffccffcfffcffcfcccccffffcfcfffff0000ffff0000a8a8a0a0aaaaa0a0ff00ff00ff00ff00ecec0000efef0000cccccccccfcfcfcfaaaaaaaaaaaaaaaa
  | 0, 1 => 0xcccccccccccccccc0f0f00000f0f0000ffccff00ffcfff00f0f0f0f0f0f0f0f0f0f00000f0f00000aaaaffffaaaafffffccc0000ffcf0000cccc0000cfcf0000
  | 0, 2 => 0xffff0000ffffffccffccf0c0f0c0f0f00000ffff0f0f5555555555555555aaaa8888aaaa8a8a00ff00ff00f000f0ffff0000f0f00000ff00ff00f000f000
  | 0, 3 => 0xf0f0fffff0f0ffffaaaaaa00aaaaaa00ff0000ffff0000ffff00ff00ff0fff0fff00ff00f00ff00fffcc0000ffcf0000ffffffff00000000aa55aa55aa55aa55
  | 0, 4 => 0xffffffff000000ffffffccccffffcfcfffffff00ffffff00ff000000ff000000aaaa0000aaaa000000ffff0000ffff00cccccccccccfcccfcccccccccdcdcdcd
  | 0, 5 => 0xaaaaafafaaaaafaffffffffff0f0f0f0cccccccccfcccfcca0a0a0a0afafafaff0f00f0ff0f00f0f00ff00ff00ff00fff000f000f000f0005555ff005555ff00
  | 0, 6 => 0xf0f0f0f0fffff0f0aaaaaaaaaaaaa0a0ff00ff00ff0fff00fcf0fcf0fff0fff0f0fff0fff0fff0ffccffccffcfffcfffcccccccccfcfccccaaaaaaffaaaaaaff
  | 0, 7 => 0xf0c0f0c0f0c0f0c0f0f0f0f0fff0fff0f0f0c0c0f0f0c0c00000ffff0f0ff0f0a0a0a0a0a0a0a0a000ff00ff0fff0fffccccccffcfcfcfffececececefefefef
  | 0, 8 => 0xcccccc00cfcfcf00ff00ff00fa00fa00ffff0000f0f00f0ffcccfcccffcfffcf0f0f0f0f0f0f0f0fff00ff00ff00f000ffcc0000ffcc0000ccccccffccccccff
  | 0, 9 => 0xcccccccccfcfcfccaa88aa88aa8aaa8af0f0f0fff0f0f0fffcfcf0f0fffff0f0f0f0f000f0f0f00055550000555500000033003300300030aaaa0000aaaa0a0a
  | 0, 10 => 0xcceecceecceecceeeeee0000efef0000aaaa5555aaaa5555aaaa00ffaaaa00fff00ff00ff00ff00ff000f000ff0fff0fcc00cc00cf00cf00000000000f0f0f0f
  | 0, 11 => 0xffffff00f0f0f000aaaaaaaaaaaaafaf000000000f0f0000fafafffffafafffffffffffffafafafaa0a0f0f0a0a0f0f0ffffff00fffff000fcfefcfefcfefcfe
  | 0, 12 => 0xffff0000f0f0fffffffffffff0f0fffffffff0f0f000ffaa0000ffaa000055550055555500550000ff000000ff00aaaaff00aaaaff00ffff0000ffff0f0f
  | 0, 13 => 0xffffffff00f000f0000000ff000000ffffffffffa0a0f0f05555550055555500ffff00ffffff00ff00ff00aa00ff00aafffffffff0f0fffff000fffff000ffff
  | 0, 14 => 0xaaaafffaaaaafffa0055005500550055ddccccccddcccccc000000000f0fffff00000f0f00000f0fffffaaaaffffaaaaffffffffa0a0a0a0fff0fff0fff0fff0
  | 0, 15 => 0xffff00aaffff00aaaaaa00aaaaaa00aa0f0f0f000f0f0f00ff00ffffff00ffffffff0000fafa00000f0f0fff0f0f0fffaaaaaa00aaaaa0005555555055555550
  | 1, 0 => 0xffaaffffffaaffffaa00ff00aa00ff0000ffffff00fffffff0f0f0f0f0f0ffff5555505055555050ffffffff0000f0f00f0f0f0f0f0f0000ffffffff00aa00aa
  | 1, 1 => 0xfffff0f0fffff0f0f0f0f0f5f0f0f0f500aaffff00aaffffffaaffaaffaaffaa000000ff0f0f0fffaaaaffaaaaaaffaaf5f0f0f0f5f0f0f000ff000000ff0000
  | 1, 2 => 0xf0f00000f0f0ccccccddccccccddfffffffff0f00000aaaaaaa0aaaaaaa0a0a0ffffa0a0ffffffffffaaffffffaaaa00aa00aa00aa00fffffffff000f000
  | 1, 3 => 0x5555555555555050ffccffffffccffff5555ffff5555fffffffffffff0f0f0ff555555ff555555fffff00000fff00000fafafafafafafafaff00aa00ff00aa00
  | 1, 4 => 0xffff0000fff000000f0f0f0a0f0f0f0a0000ff550000ff55fffffffffff0fff000f000f000f000f0f0f0f0a0f0f0f0a00000ffaa0000ffaaf0faf0faf0faf0fa
  | 1, 5 => 0xf000f0f0f000f0f0ffffffffcceecceeaaaa0f0faaaa0f0faaaaa0a0aaaaa0a0ff55ff00ff55ff00f0ff0000f0ff0000aaaaaaaaafafafaff0fff0f0f0fff0f0
  | 1, 6 => 0xaaaa0000aaaaff00ff00ff05ff05000000000f000f00f0f5f0f5f0f5f0f5ff0fff00ff0fff000f000f000f000f00f000ff00f000ff00ffffffff55000000
  | 1, 7 => 0xf0f0f00aaaafafaaaaafafaaaaaffffaaaafafa00000000ffff0f0faaffaaffaaffaaff00aa00aa00aa00aaf0f0f5f5f0f0f5f5ffff5500ffff5500
  | 1, 8 => 0xff0fff0f0000555500005555f0f0fff0f0f0fff0aaaaaaafaaaaaaafcccccccfcccccccfaaaaafffaaaaafffff00ff00ff00ff0fffffaaaafafaaaaa
  | 1, 9 => 0x55005500550055000000000005050505ff00ff00f000ff00ffffaaaaf0f0a0a05555ff555555ff5533113311331133110000fff00000fff0eeeeeeeeefefefef
  | 1, 10 => 0xffffff00fff0ff00ffffffffccccccff00000000000f000fffffffff0000005500ff00ff00fa00facccccccccccccfcff5f5f0f0f5f5f0f0fffffffffffafffa
  | 1, 11 => 0xff00ff00ff00f05500000055000000fffffffff000f0f0fcfcfcfffcfcfcff0000000000000f0fffff0f00ffff0f00000f000f000f000f0000ffff0f0fffff
  | 1, 12 => 0xfffaaaaafffaaaaaaaff00ffaaff00ff00ff00f000ff00f0fff0fffffff0ffff000055ff000055ffffffffff0000000f000000000fff0fffffffffaaf0f0f0a0
  | 1, 13 => 0xff00ffaaff00ffaafffa0000fffa0000fff0f0f0fff0f0f0ffaaff00ffaaff00fffffffffff0f0f0fffffff0fffffff0ffff0055ffff0055ffaaaaaaffaaaaaa
  | 1, 14 => 0xfffffafafffffafaaaff0000aaff0000fffffffffffffff0fffff000fffff000aaffaaaaaaffaaaaff00f000ff00f000ffaaffaaf0a0f0a00055000000550000
  | 1, 15 => 0xffffaa00ffffaa000000005500000055005500ff005500ffffffffa0ffffffa0aa00ffffaa00ffff000f0000000f0000fffaf0f0fffaf0f000005f5f00005f5f
  | 2, 0 => 0xfffafafafffafafafff0ff00fff0ff00fffafffafffafffa0055ffff0055ffffffffa0a0ffffa0a00000000f0000000ffffffffffffff000ffaaffaafaaafaaa
  | 2, 1 => 0xff00fff0ff00fff0fffffffffffffafaffaafaaaffaafaaaffa0ffa0ffa0ffa000000fff00000fffffaaf0a0ffaaf0a0ff00ff55ff00ff55ffff00f0ffff00f0
  | 2, 2 => 0x55555500555555ff00ff0fff00ff0f00000505000005050005000500050005fffffffffff0ff00aa00aaaaaa00aaaafffffffafffffffa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x182c020a4018240200401818100040281c0c0040280c020440180802004
  | 5, 0, 0 => 0x187c02000ba814060c008794321d0603c00a1c06004001750286c180f002868060c008014320c078602ea050b030020050280c2a010028140e0c0085140a100600428a0305804100050280c180109a81418010004942210078001ca050683002005
  | 5, 0, 1 => 0x2870182d0028140e0c0080140a100600400a050803c002c5028702a0f00283002001505d4322b0780054a05038a4020050c890180f14289c3a0c0780144c030602000a2512030020050183002230ba864180f1188940a100608400a050803040005
  | 5, 0, 2 => 0x283002001d2814060c1c80140a031c00400a0305804001750c8301e1e11281406370080140a1c0600446a050183002365028d4180100281406340080140a031980400a05060c8020050284018310028643a0c078c1432031583c5ea2e0e8301e005
  | 5, 0, 3 => 0x280c88010028643a0f0010d40a030600414a070600400175029081801002864820c200014200c008002ea05038fc020050183002140ba864180f0a08940a030300400a05018f8020050280c7a010028141801118a94060c0780078a030080076175
  | 5, 0, 4 => 0xc8749a0f002814064c0080140a031f80400a190e92c1e0050280c18012528141801001254321d0603c46a0314804001750280c1801242814060c2380140a1c0080076a11080301e0a50287016010028148c0c0080145c0b0782854a45018301e005
  | 5, 0, 5 => 0x287018010028643a0c200014060c008282ea050e0a40200501830020811a80c160f0514140a030613c00a0506004282a50281c18012728140e0c0088d40a100600446a0501804002c508840180f25281402001d8a940a1c0600428a0505804002a5
  | 5, 0, 6 => 0xc8301e551528643a0c07851432240603ca8a192983c00175038681801002844201f0780140a03060049ca0501948020050280c96010028140e0c2880140a290080054a0519804002a517040160f0528643a0c07879432240610060a050187c02005
  | 5, 0, 7 => 0x503804003b50284002001da8140e0b0080140a100580400a030615802005
  | 6, 0, 0 => 0xc80c960f0a05d8061f078002e50617118180f0005d80a110603c003a60280c180f0f14185c050187c1e0060e0301e000b941832032e03cb417617014380c0780185c050603c281262d814060c0080185c0307828b41762c844060c07801832052c15c002a60c814060f1810d84e050603c002a6
  | 6, 0, 1 => 0xc8301e0a118a984a240603c005060c814180f318a9832050603c00226018301e230b941832030603c946260c80c180f3085d85c050603c6c2a63000c180f001758be050603c002a60c814060c078bd85c05018301e5e6000b8060b0782943205018ac1e0060280c18012880180a0306004005d6
  | 6, 0, 2 => 0x170401e002185d85c03120301e4a61700c180f0519d85c030603c1462633044840c0780185c030603c941760c814480c200018ca030603c0017617014180f118e985c25120301e1e60c990060c07929832050192c1e0a61701406520780180a0312030020060287018010014180a030600400176
  | 6, 0, 3 => 0x38814060c07829832701483c141763780c180f0005d8180f000a82e5060c814180f050a9832251203c4643602870200c078018322406100006e63680c180f0505d832050192c1e3060c894480c079b180a0306004465060c9ac180f001a985c05019341e00634840180f0005d85c033403c00176
  | 6, 0, 4 => 0xc890180f0f1b9832030603cee1760c814180f0c1d9800050182c02005000643a0c0780140a100603c005060c814060c3a85180a11210301e00608840180f0005d8320507878862a630014060c008018060c078002e7460c82c1e00151cd85c0b078005417639014060c0080185c050183c14436
  | 6, 0, 5 => 0x140601000ed4327f0603cfc2a60c814060f0f1f585c05080301e1e60c814180f180a985c051483c001260c9acf80c0780180a7b080301e0060c80c1e003d05d83205019341e3061703c003b1505d85c05080301e7960c814060c2000185c051983c001261700c3e0f0a05d83205018301e786
  | 6, 0, 6 => 0x17040180f1185d8326b0603c142a60ca1c180f4305d85c050187c1e0a60c894180f11a1585c0501a101e00617094480c07851832050603d062a641014060c078298320f1190c541760283002001514185c03060040017617014060f002059000c0780054176170403e0f0005d83272018301e556
  | 6, 0, 7 => 0xc80c180f0023585c0c078505417602a30060c00801832251212c1e2360c80c160f179cd80a030603c008b613814060c078798320307a288617617014180f0004985c05018301e2f60c8140689078518326b0603c4688639044200c07801832251203c007d613814060c2000185c05210301e236
  | 6, 0, 8 => 0xca3c060b0782980a030603c6c5060c80c9a0f0005d80a350603c005061701406150780185c11018301e0a613894480c078018320501a381e006000140e0c008014000508030020050c814060f0a1f580a031983c005060c814960f0f0a98000501830021450c890180f0a1b9832050603c942a6
  | 6, 0, 9 => 0xc814060c4b00192a030603c1417602844200f0010d832030603d281762f814060f000ed832031203c144361700c1e004985d8320307828861760280c6e0f0014185c050603c142a602870180f1194184c0501830020062f814060c0787983292320301e91648014060c078298be050182c1e006
  | 6, 0, 10 => 0xca68060c078298320501830803060c814960f0a0a980a0c07800745061700c3e0f0005d8060b078002e5060c9f0180f0a18985c1c0603c001760ca641e3b1505d84e05018301e146138301e001505d8326b0603c942a61297c480c07801832924c0301e2360c87c1e001525d85c050183080006
  | 6, 0, 11 => 0xc80c180f052858320c07a28541762f814060c07851832035003c001760c814060c079b185c33078005417617014060c07a7d80a1101830020060c8153c0c20001832050603d3a2a64e014060c07801832030603c5e1760c80c180f4d85d8060f000ec2e5060c80c180f05215832030603cfc176
  | 6, 0, 12 => 0xc894480f0f10d8320c2b8005417617014200c078d9832032583c1417602844200c0788d85c11018301e4a61700c960f0005d80a0305804005062f814200c0780180005018a4020050c80d440f0005d85c050e030020060c894480c0782985c2907800541761701406330785180a0c0788c54506
  | 6, 0, 13 => 0xc890180f001b98320c0780054a560c8301e0a1505d80a031f03c0050633044060f0010d85c0501830022360c894480c078c18d2030603c006760c80c480f2510d8320307828866260c80c1e4a2185d80a03008007650652040180f0005d85c050603c942a60c8943a0c07801832330780146176
  | 6, 0, 14 => 0x17040160f0005d832250603c3c85602a9c200c0780183203061000017617014180f0a0e980a420603c00506080301e000b941832050183c00a660c814060f001f585c03078001c1760c814060c0795180a0c0780054746018301e140b94185c0307828861763880c180f0505d832240603c142a6
  | 6, 0, 15 => 0x13890180f001b985c035783c001760280c180f0514195c050615c002a60c814060c07ab583225120301eac60c80c180f25215832ab120301e1460ca68060c0792985c0501aa81e006170141801000a98320c078c05417600064060c0795545c030f83c0067602840180f5480185c055403c002a6
  | 6, 1, 0 => 0xc894484b0787980a0706004005062f814480c0780183225120301e4a60284018010014185c030f83c14176029c0060c0080185c0501ad01e0060c894480f0a10d832055983c00b2617014060b0782985c035883c001760280c18010a141904030603c1417658014060c0785185c100780076176
  | 6, 1, 1 => 0xc83c28431505d904050187c1e00602918180f0014185c055b0301e0060c8301eac1505d85c05018301e6c60c9f0180f001898cc11018301e236170301e000905d832050183c5e4360280c1801002d583205019341e23613814060c0780185c050183c143b60c80c560f001cd8be05018a41e006
  | 6, 1, 2 => 0xc9ac180f0a22183205018301e6360280c180f24141832052683c002a60cae0060c0792985c05210301e146170146a0c0780180a1c078007650617040180f0a05d8320c0782854b760c894180f0a2158be05018301e0060c890180f250a98320c07828546260c8301e4a1505d80a1c0583c00506
  | 6, 1, 3 => 0xc814180f4a0a98320c07aed741760c8301e913b05d83205018301e1860c8143a0c0780185c240603c006e617014061f0788d8320507828862a6170301e0a1505d85c05018dc1e0060c9fc180f000a985c0501ae41e0064800c180f0505d85c050e0301e236018a41e000b9418cc110603c002a6
  | 6, 1, 4 => 0x280c180f002fd80a0314804005060c9f0180f451898321d0603c006e60c81406400010d83225120301e9d60ca30180f4305d8320501830ea4a617014660f118a98320c07af85417617014200c0782985c05018301ebd6018301e000baf185c050183c007d60280c180f25141832251212c1e146
  | 6, 1, 5 => 0x3280c960f0005d80a0f000ec5450602870060c0080194805080301e23602870180f0a14198005080301e006170143e0f000a985c030603c3c1760282c1e0015141920050187c1e0060c890180f181b985c110187c1e00602840180f0017583225320301e9160c814060c07829948050183002006
  | 6, 1, 6 => 0x2844200f000ed8320501a241e4a602870180f002d585c0507800861260c80c180f3605d85c7c0603c006260c814060c07b0980a0307800585060c8301e9d1505d900030603c0017617015820c07801832050603c5e2a60c895300c0788d832ab120301e0060c814180f4d8a983205018301e306
  | 6, 1, 7 => 0xc8141e4a218a984e05018301e3060c814060c2008d85c0501804003b60c814060c078a185c05210301e36602840180f1194183205018301ec460c9ac060c0782983205460301e1860ca48480c0787984a05018300200617014060b008018320501831860060c9f0180f0518983203120301e6c6
  | 6, 1, 8 => 0x280c1801000a9832030603c14c96028301e141514180003060040017517044060f0003980a030632002006378301e001505d800190603c002250c9ac060c078c185c05080301e4a61701406290782980a0c0780054c760c814064b200018320c0788c54c661700d8a0f0005d80019018ac1e005
  | 6, 1, 9 => 0xc80c960f1185d80a1c1483c005060280c18010400185c05018301e0a60c80c180f6585d80a03060c4005060c894480c0788d85c050603c461260c8141840000a983205019348000602844200c078518320307800fa176170141e00070a98320506001942a64a8301e001505d800190294c1e005
  | 6, 1, 10 => 0xc9ac060c0792985c03078287617617014060c078c191e0501830020060ca3c060b078bd8cc110183c003b62d814180f000e985c05038300200617014200c0080185c030583c1417602840180f0033985ccd0603c0017617014060c0085199805080301e006018301e0a0b94183205019341e1e6
  | 6, 1, 11 => 0x280c3e0f001418324b078005417617014060c6900185c0501b441e4a668014200c0780180a1c0603c005060c814065c079698cc0501830020060c814060f3610d83203078bc861760c8301e231505d83225121341e00617014060f0516983205558301ecf60c890180f0521984e030603c00176
  | 6, 1, 12 => 0x28a41e00151418324d078005417602840180f0035585c030603c6c1766a014060c0780183205018301e6160c80c180f4505d80a3307800545061700c660f0005d85c050e03c003b62f80c180f0005d85c050603c00d360c894480c07a518320c07800548d64100c3e0f0005d85c050e02c1e006
  | 6, 1, 13 => 0xc8901e00219b9832030615c001761700c3e0f1185d8320f0510c541760280ca40f0014180a032583c00506000640a0c0786145c0501830420061703c00431505d8cc11018301e1460c814f80c200018e20c078005417617014060c1000183205019341e14647844200c07801832030603cc6176
  | 6, 1, 14 => 0xc814e02907829832030603c1417636814060c078299ae05080301e00617094480c0788d85c05018a4020066b014060c200018d205080301e0060c894480c07a6d85c05019a01e00617040180f0505d85c030603d7a1760c814060c079558b6100603c0017633044200c078018321d120301e006
  | 6, 1, 15 => 0x58014060c079298b211080301e006170301e001d05d8322907801b21761700c1e005905d800050e030020051707c1e001505d83203078788617617014380c07851832ab120301e4a617014180f0f0a9920030f83c001760c814064b079b183203120301e0a602840180f003619040c0780054176
  | 6, 2, 0 => 0xc80c480c078c1832030f83c1497617014060f000b185c050807c1e00602840160f00141832030603c601764e014064d0780185c0501aa01e0060880c180f0036d8320c078290a2a60c8301e7e1505d8320c078010a6e60cb68060f00039832030e8301e0060c830160f050a985c050187c1e146
  | 6, 2, 1 => 0xc8150e0c07a198320501b70800060280c180154801832030603d061760c894180f000898000501830022350c890180f119b980a10078007650617014660f0a0a98327c07800866260183002000b941832a007800541760c814060c2007985c0c0788c541760c814180f360a984e050183c00436
  | 6, 2, 2 => 0x70014060c078019200c07800541761700c180f4505d85c050603c00df633044060c078d98cc11018a41e0060c9c8180f3f0a980a0c07800245062f814060f0010d94805080301e1460c815560c07b798322512030800060c890960f001b99ba030603c001760c814060f119f5832240603c14626
  | 6, 2, 3 => 0x2840180f0a14184e05018301e2363300c180f0036185c420603c001760c80c480c079298320507800fa2a60c80c960f0f05d832030603c14626018301e000bb858320c07828549760c80c180f2505d85c050780076126000141801000a9432242683c006e61700c520f0505d85c050583c00126
  | 6, 2, 4 => 0xc814060f0510d85c030603c1417617015540f000a985c050e0a41e00613814064b07801832050603d962a617014200f0003983205018308014617014060c1880180a030a83c005060281c060c0080183264018301e0a60280c200c008018327c0603c466260c814064d078018320c2000054176
  | 6, 2, 5 => 0x13814064d07801832030603caac661701406330788d8be05018301e2364a814060c0782980a03060b40050671014060c078018320c078785417617014060f0024d85c03120301e0a60ca3c062b07801832052583c462a6
  | 7, 0, 0 => 0xc80c180f001d82ee190280c180f0038dcc005018301e002838640a03688301e4a7000b80a1c0603c00c190280c180f181b9c3205018301e1436380032054c83c762a60c89518240603c00e720280c180f00141c328c018301e230bb8640a031203c464370c8940a240780086e190280c180f05169c328f0280c180f2538640a030788c86177
  | 7, 0, 1 => 0xca3c0a0b0780054e000280c1e001d94185c05088301e001538b80a0c0780054887330b80a420603c00e190280c180f0a189c320c0780054175bb9944a05018301e0070ca3c060c078002ee190603c002a0b989c002e0280c3e0f00316c5c05080301e00700014060b07800a0c000c894480c0785183225028301e14153800328c0603d22176
  | 7, 0, 2 => 0xc81532330780054e2e1280c180f0005dc5c05018301ea90038005c051483c002a60c8141e00218a82ee190280c180f4e8a9c5c055380c180f0038640ae4018301e007000b80a330780054c1902990060c07851c0019018301e9d0bb0644a64018301e0070c80c660c078002ee000c814060c078bd85c030603c00172838640aab018301e007
  | 7, 0, 3 => 0x17014200c078002ee19028301e14678a9c32030f8301e230bb800320c07850541760c814180f7308c54e190280c180f11a15c32920280c180f0f38644a050603c008570c81534030603c46e190603c00431505dc5c0501890180f0a38644a030603c141770c814180f000a9cae190280c180f0a1cdc5c05018301e140bb865180c0780054177
  | 7, 0, 4 => 0xc8940a0307800f4e2e0280c180100141c320501830d00f0038640a8c4c0301e0070c9f006240603c00e190183c00430705dc00190280c1e4a21b0014805080301e0060c9f0060c078002ee1935814180f00221c0019028cc1e0051b0640a8c0603d22767000640a0c2b80054c9512814060c07801c32050603c004a153864060c078282e977
  | 7, 0, 5 => 0xc80c180f050a82ee000280c180f0a141832030603c00173738b8060c07800541770c9c80a0f0010c54e196d014060f0010dc0019028301e0a153064060f05000861770c895d0240603c00e1912814484b07801c32030603c281763381518030603c005070ca484a240603c00e1902b9c060c07801c0019018301e236330644a05120301e237
  | 7, 0, 6 => 0x640a030610000c1947814180f0a0a9c3287018301e000bb864060c07aec001770c814061f0603c28e0002840180f0014185c7202840180f0038640a030f83c009770c814180f0a0a8ece190280c180f25379c002e0280c1e00073064060c078016417700254060c078002ec190f8301e001505dc32e90280c180f00386406240603c006e7
  | 7, 0, 7 => 0xc9ac060c078002ee19491c8060c0788dc3205198301e141538640ab3018301e0070c814060c078298ce1902890180f118a9c32250280c180f11ba905c050183c004370c8140699078ec2ee19018301e005185dc327c0603c00173138005c050802c1e00617014060c078018ce1975014060f0010dc32050603c462a0bb8640a03540301e007
  | 7, 0, 8 => 0xb80a0c0780024c190280c180f05219c3205018301e146cb8b80a031483c001770c814060c07800d8e190280c180f4505dc3205018301e1444386524054c0301e0070c8301e00152202ee194780c180f0505dc5c8f018301e000bb864e00307800861770c814060f0010cece1902ba0060c07851c32920280c180f0a38005c050803c003b6
  | 7, 0, 9 => 0x170940a030780086e000c814180f560a983203060a41e0a0bb9c44a05018301e0070c815dc030603c00e19018301e000bb25c327c018301e003138644a050603c002a70cbb4060c078002ee1939014180f118a9c32ec018301e000bbbac5c05018301e00700064060c0788c2ec661700c180f0005dc32030603c14230bb8644a05019341e007
  | 7, 0, 10 => 0x2844060c07800a0e1975014060c0788dc32053200c180f0038b80a8c080301e007000640a0c0792854c2e60014060c07801c32250280c180f4a3800320507850862a60c9c8d6030603c00e000c80c960f0005d85c057880c180f0038b80a030603c005d70c80c480c078502ee1902a301e00218a9c3205018301e00783865de030603c00177
  | 7, 0, 11 => 0xc8301e0a000a82ee190280c480c07829c0005018a41e00283065d4050192c1e0070c814060c078282ee2e02870180f00141c320c0780054ba0bb8640a0c07aec282a70c814060c07800e6e0017014200c078518327c018301e0a0bb8640a0307800867d70ca3c0a030f83c00ea417014060c0788dc32053e00c1e0021b8b8f8030603c00177
  | 7, 0, 12 => 0xc9ac0a0c0785054e193900c480c07851c32050183c00433738640a03790301eac700064060f0510c2ec193f80c180f000a9c3272018301e140bb8640a030f8a41e0070c814060c0780126e2e02844060f000edc002e0183c00430bb0640a030603c14147001c4060c078002ec193800c180f1185dc3205018301e233b38640aaa0603c002a7
  | 7, 0, 13 => 0xc80c180f051682ee1902a30180f118a9c5c250280c180f11b86406240603c00c670ca1c060c078282ee19018301e000bb19c32034c0301e000bba905c050603c002a70c8940a030603d36e5b0280c200c07801c32ea028301e001538640a03198301e23717014060c0788ca0e194780c180f5605dc0019028301ebb5d300032050603d22766
  | 7, 0, 14 => 0xc8940a7c0603c00e001700c3e0f0005d832055580c180f2538b84a050192c1e0070c814061f0603c00e197a00c180f0005dc32700603c002a0bb8640a0c07800547670cba80a030603d28e1901bc8180f0005dc32250280d440f003864060c078003c177171800a030603c00e004100c180f0005d832720280c180f0538640a0c07bcc002a7
  | 7, 0, 15 => 0xcb90060c078002ee000c814060c079b1920250280c180f0038652405018301e0070c814060c07ab02ee1912a3c060b07801c328f0280c1e0007380032050603d3a2a61701422030603c28e2e028301e0015141c32030603c00860bb8640a0c07800546a70c8141e00218a910e19018301e140b989c001901830160f0530640a7c018301e237
  | 7, 1, 0 => 0x29c0060c07800a0e190603c00911505dc32050183c28430bb8640a030603c466e70c894060f0010c2ee1912814480c07879c5c0508840180f0038640a035003c002a717014060c0788c54e0017094480c0780185c25028301e001539985c050183c004370c81406240603d58e1902ba0060c07801c002e018301e230bb0640a030603d76767
  | 7, 1, 1 => 0x17014c8030603c00e2e0280c180f00339c32053e0301e00153814060c07800a0b570c814060c078296ee190280c960f001b9c3205018301ebb11b8640a03120301e4a70c814060c07828c4e2e66014060c07801c3205018301e4a0bb8b80a030603c006770ca30060c078502ee190280c480f0a10ddea2e0280c180f0038644a244c8301e007
  | 7, 1, 2 => 0xc81518030603c14e00170301e001505d8326b0280c180f11b8b80a030603c1417700240060c078002ec190280c180f7b001c3203120301e000bb8640a03268301e00717014060c07800e6e19029c0520f0005dc3203061a01e000bb9980a11018301e0070c8940a030610000e190280c180f45001c320576090180f11b8640a0f0010c1c2a7
  | 7, 1, 3 => 0x2540a0c0780054c190280c180f5f05dc32f7018301e000bbb405c05018301e0070c830160f000a82ee194c8301e001505dc320307800862a0bb8000005018300200500064480c07800dcc19028301e00151b9c3205018301e0a21b8651e05018301e2f700064180f050a82ec190280c9a0f001b9c006f028301e0015316c5c05230301e007
  | 7, 1, 4 => 0xc815f2030603c00e1902bb4060c0788dc3205018301e007c39985c05018301e2370c8301e001d8a82ee2e01840180f0005dc32030f8301e140bb864061f078002e9770c814060c078510ae197523c060b07801c32054d00c180f0a380032050183c007d600064060c078292ec1939014060c07929c320c078010a2a0bb8640a0c0788c54887
  | 7, 1, 5 => 0x17014061f0603c00e000c80c180f0f05d832250192c1e000bb8b91e11018301e0070c814060c07801f4e19120301e000b989c5c05018301e006ab864e403120301e0070c8940a240603c28e1902a30180f4885dc322501890180f11b864e4030603c001770c894060c0788c2ee190280c1e00072c9c32050183c00436338640a030603c14007
  | 7, 1, 6 => 0xc814c8030603d22e6617014180f000a9c32030603c14860bb96c5c030603c001770009c0a030603c00ca40280c180f00141c320501890180f4eb9985c11018301e0070c814060c07a742ee190280c180f18001c328f0183c00430bb8b80a11018a41e0070c814180f001f854e2e47814180f000a9c32050187c180f0538640a030603c3c2a7
  | 7, 1, 7 => 0xc814480c0785054e2e6b814060c07801c32253900c180f11b8640a0c07850541770c80c180f118a82ee19128301e001505dc3205018301e007db8b80ae8018301e00717014180f000a824ea417014060b07801c5c920280c180f003865d405018301e1e70c814060c07ab0e6e6917014060c07801c00193e0301e003130640aec0603c002a7
  | 7, 1, 8 => 0xc814f80c07800dce190280c180f11b19c320501a60180f11b8644a054c0301e0070c990060c078002ee190280c180f003f9c32054600c180f2538640a030603c00fd717014060c0780110e195c014060c07851d482e0280c1e001db8b80a030603c00d8702870060c07800a0e190603c002a0ba5dc00190292c1e00153065f805018301e007
  | 7, 1, 9 => 0xc80c480c078282ee000c80c180f0508d83205018301e0072b8940a030603c005071701600100603c00e2e0280c160f00141c320501a64660f0038b806240603c001770c80c180f0005ce6e000c814060c07a298328f0187c1e000bb8005c05018cc1e0060c9f0060f0010c2ee1975094480c07801c005f0280c180f003065fe030603c00177
  | 7, 1, 10 => 0x170940a030603c3ce19018301e004985dc3272028301e141538640a030603c01027170940a030583c00e193900c180f118a9c32030603c14140bba540a030603c001770c814060c07b9846e000c9fc180f000a9a02900280c180f0038005c0507800862a6001c40a0c0780054c19029c0180f118a9c320501bc8180f11b8644a05790301e007
  | 7, 1, 11 => 0x17014060c0782800e1975014060c07851c320546190180f48b864e464018301e0070c814180f000a98ce1912890180f0008dcca250280c960f0038b84a050183c003b70016c0a100603c00c190183c00435905dc328f028301eac153864e4030603c006270c8951e240603c00e194780c180f1185dc5c050183c003b283864061f1483c00177
  | 7, 1, 12 => 0x520b80a100603c00e1902acc060f0010dc3205018301e00823814060c07800545070c9c8060c078282ee2e3900c480c07801c32050603c001e1538640a032e0301e0070000c180f0005ca0c2e3900c180f0005dc00190280c180f05306606030603c001770c8940a030788c86e190280c1840001b9d482e0280c180f0a38644a05018301e6c7
  | 7, 1, 13 => 0xc814060c0780142e190280c180f0f1b9c327c018301e230bb8142203080301e0070c894f80c078002ee0017014180f000e98328f0603c002a0bb864e0030603c281770c814060c07850ece000c814520f003658002e0280c1e00593064061f0603c0017700064060b07800e6c001700c160f0005d832030603d1417313865e8050603c002a7
  | 7, 1, 14 => 0xcba0060c078002ee190280c960f0005dc000501830020028306418290780054177000640aa00780054c190280c660c07851d0005018301e0015386524030603c00177000b80a0c0788c54c2e0280c180f0a141c32330603c002a0bb864180f0008c541770cba80af20603c00e000c814060c078c180019028301e7e1530005c030780076176
  | 7, 1, 15 => 0xc80c180f0505cc4e8f0280c180f00141c5c030603c001733b8b8060c078002e6270c894480c07800dce1902a30180f0a0a9c32030612c1e000bb8640a70018301e0a7170940a030603c28e2e02840180f00141c00190280c180f41b0640a030788c862a7000644a240780086c19128141e00218a9c329201890180f00380032030788c86176
  | 7, 2, 0 => 0x33014060c07800a0e19029f0060c07851c32030603d14000bb86406240603c284a70cc18060c078002ee1902990060f0010dc3305018301e000bb864060c07850941770c9f0180f000a82ee19018301e006c85dc32030603c14175bb8644a050183c007d71701406100603c46e2e12814200c07801d2a05018301e003a3864060c0780110177
  | 7, 2, 1 => 0xc80c180f0510c2ee190280c180f05245c329202a30180f48b800320f0010c541760c8940a032583c46e194600c180f0505dccc2e0280c160f0038657005018301e0070c814060f0510c2ee2e4600c180f0005dc0090028301e001530640a03078008673717014060f0010c2ee710280c180f0005dc32058380c180f003800328f0583c002a6
  | 7, 2, 2 => 0xb80a420603c00c0017040180f0005d80005018301e0070b1985c050183c003b70c80c180f000382ee190280c180f0a1b9c00190280c180f2530640a030603c144a7000644a0c078010ac2e02c00060c07801c322501890180f0f38b80a030603c282a70cbdc0a0c0780054e190603c002a0b9b9c3225018301e1e0bb8005c030603c28176
  | 7, 2, 3 => 0xc8940a034c83c76e196d014060c07801c001912890180f11b0644a050603c462a70c80c180f050002ee190603c002a5185dc3308028301e00153a080a030603c001770cbb0060c0788c2ee2712814060c07801c3205540301e00153864060c07801741770c814060c07aec28e000c9ac180f002219482e0280c520f003864180f5d80054177
  | 7, 2, 4 => 0xc81406990603c14e000c814180f0f0a98001912890960f0030644a052583c002a70c814065c0603c14e1902c24060c07801c326b0603c002a0bb8640a030f83c007370c814060c07851bce2e0280c3e0f0005dc3205018301e23313864e0031483c001770c80c18af078002ee0017014060c0782983203120301e0a0038640a03550301e007
  | 7, 2, 5 => 0x17014060c0788c2ee252f814060c07801c00190187c1e004bb0640a030603c143b70c814e0030603c94e2e0280c520f00141c32ea0280c180f0038651e0507800862a70c814c8030603c46e190187c180f0505dc32050187c1e0021b8b8061f0603c001770c81406b40603c00e190280c180b07829c326b0280c180f0a3864060c5883c00177
  | 7, 2, 6 => 0xcc30060c078002ee1949014060f0010dc001901a641e3b0bb1a45c030603c001770c814060c0780216e000c8301e231505d85c250280c520f0038b91e05080301e0070c814060c07bcc00e1902c28060c07801c5c0501890180f11b8b84a05120301e0072d8b80a0c0780054e1949190060c07801c32050603c282a4438640a030603c46737
  | 7, 2, 7 => 0xc814180f000a96ef0e17014060c07801ccc2e02840180f003864e46b0603c002a7000b80a460603c00c191280c480c07851c328c018301e910bb8640b0d018301e0070c894060c078502ee2e02870060c07801c00050e0301e002830640aed018301e1470c814060c07800ece1902ba0060f0010dc32030603c00fb0bb9985c05018301e147
  | 7, 2, 8 => 0xc814180f050a82ee000280c180f1194180019018301e8a0bb064060c078022217717014f6030603c00e19028301e00151cdc5c050603c002a0bba400a030603c001770cc400a030603c00e197f814180f000a9c328f0182c1e000bb8640a030603c006a70c814c80c0780054e2e0880c180f0005dc32050183c00434438661e030603c00177
  | 7, 2, 9 => 0xc80c180f05000c4e19018301e141505dc32030603c004a0bb8651e050603c462a70c80c180f0a33c2ee190280c180f0525dc32050187c180f11b8644a240603c001e700064e40c0788c54c190280d720c07801c32250280c180f053864062407800861770280c180f54800a0e1902890180f001b9c3205460301e001538005c031483c00176
  | 7, 2, 10 => 0xc815d0030603c46e193900c180f11b19c327201a60180f11b8652405018301e2370c8940a030603c60e2e39044060c07801c3205198301e231538005c050803c0043617014060c07801b6e190280c180f001f5c002e0280c180f2530640a030615c002a70c814f8030603c00e1901890180f00129c5c5902840180f0038644a050183c3c437
  | 7, 2, 11 => 0xca480a032583c00e000c80c480c0782983205018301e0a153864065c0603c001770c814060c07800dce190280c480c07879c32720183c00430bb80032030603c141760c814060c078782ee00028301e001514185c72028301e0015386606050603c002a70c814060f0500086e2e018301e0a0005dc3205018301e146338640a034c0301e147
  | 7, 2, 12 => 0xca3c060c078502ee00170141e001d8a980a03080301e002838640a87018301e0070c814060c0788db2e19029c0180f0a0a9c320501bc8180f0a38000a11080301e00600014060c07800e8c19018301e004285dc3205018301e234438640a1f0603c002a70c8940a0c0780110e194d00c180f0005dc002e0282c1e00153064e4031203c00437
  | 7, 2, 13 => 0x640a0f1190c54c1912814060c07ab1c3205740301e001538640aab018301e1470ca480a0c0780054e0017014060c0080180080028301e0015306406240603c461770c894480c078002ee6617014060c078d9ccc2e0280c520f0038640a7c0603c006270c815d8240603c00e19018301e000ba85c3205018301e2f39b8b9d405018301e007
  | 7, 2, 14 => 0xc814180f5d88c54e1939268060c07801c32250280c180f2538651e05018301e0a7000b80a100603c46c190183c00430b989c32250280c1e1421b864e0030603c141770c8162a030603c00e190280c180f00451c5c70018301e000bb8b80a030603c007670c814060c0780226f124a814060c07801c4e05018301e003738644a240603c00147
  | 7, 2, 15 => 0xc894060c078002ee193f814180f000a9c5c05018301e00093864e4030603c461770c9f0060c078502ee190280c180f0508dc3203628301e000bb96c0a030603c005070ca3c060b07800e6e2e02844060f0010dc3205828301e001538640a0c07850942a70c9ac060c07800dce190280c180f17801c32250280c960f0f3864e4030603c00857
  | 7, 3, 0 => 0xc80c180f052442ee0017014180f0a0a980a030603c00502eb8640a030603d582a70ca30060f0010c2ee190603c00141505dc0019018301eac0bb064d6050603c462a717015180c0780054e193900c480c0788dc320307800861739b8640a03060a41e0a70c894e4240603c00e1912814e02907801c32050603dec00153864480c0780054177
  | 7, 3, 1 => 0xcba80a030603d58e000c80c180f052dd8328f0280c180f41b8640a7c018301e0a70006406240603c94c190280c180f250a9c0019018301e0a3130640a030603c94cf717014f8030603c00e000c80c180f2505d832030603c144a0bb8640a0307850862a70c814180f0003854e000c80c1e142185d8001912890180f0f30644a050603c3c2a7
  | 7, 3, 2 => 0xc9c8480c0780054e194901406a207801c32050182c1e0039b8b80a030583c001770c80c180f0033c2ee000c9c0520f0005d832720603c002a0bb8644a05860301e0070019822030603c00c0501890180f00141c32050603c14001538640aec0603c462a71701406100603c28e000c814064d0780185c590280c180f003814060c078002e507
  | 7, 3, 3 => 0xc814060c07a44ece190187c1e002185dc5c050880c180f11b8644a050192c1e1470c814060c078022ce190280c180f11bf5c5c050183c003b0bb864060c0583c141771717c0a030603c00e1901a64180f0505dc32032e0301e0a0bb8b80a030603c006e70c80c180f1185cc4e1912815180c07a45c00190280c1e0a21b0005c030603c14176
  | 7, 3, 4 => 0xc8940a030603d3ae19018301e0a1d85dd482e018301e000bb8640a87018301e0a70cba80a701483c00e190280c180f00319c32ea018301e000bb80032030603d7c176
  | 8, 0, 0 => 0x640a0c07801222a7000644a050183c004370cba91e05018301e0080ca48e405018301e00800064060c1483c00177000005c05018301e2360c814060c07800462a800064060c07800461770c8151864018301e0080ca3c0a030603c002a8000651e030603c0017700065e805018301e007000640a700603c002a7000640a03790301e0070c815d003120301e0080c8940a03060a41e008
  | 8, 0, 1 => 0xc814e0030603c00178000644a05018301e237000640a0c07800762a7000b80a03080301e00700065ee05018301e007000640a0c0583c002a7000640a990603c002a7000640a0307800862a70000032030780086176000005c050603c002a6000012005018301e00600000328f0182c1e0060c814060c078280017800064f8030603c001770c8940a030603c006e8000640a8c018301e147
  | 8, 0, 2 => 0xb80a030603c0017700065fe05018301e007000640a64018301e007000640a030603c006270c9c80a70018301e008000640a030603c462a7000003225120301e006000644a050603c002a70c814060c07801221780000032030603c461760016c5c05018301e0070c8160a8c018301e008000651e050183c00437000003205018301e1e6000644a050192c1e0070ca480a8c018301e008
  | 8, 0, 3 => 0xc814e08c018301e008000000a030603c00506000b8e405018301e007000660605018301e007000640a030780086b270c814060c0780076178000651e05018301e2370c81406244c8301e0080c8940a030603c001e8000003272018301e2360c814060c0583c0017800000320c07800541760c81406990603c00178000640a030603c14177000b80a03120301e007000640a030603c00737
  | 8, 0, 4 => 0x640a030603c008870c8940a030603c001480000032050183c464360c814060c078002e978000640ae8018301e007000640a0c1483c002a7000652405018301e0070c8940a03120301e008000640a330603c002a70c8940a030603c00178000640a0c07800462a7000005c050183c003b6000651e050603c002a7000640a70018301e147000640a030f8301e007000005c050182c1e006
  | 8, 0, 5 => 0x5c05080301e006000640a030603c000e7000644a05018301e1e7000005c05018301e1460c814060c07800282a800000320507800862a600064060c0780028177000b80a8c018301e0070c894e405018301e0080006406240603c001770c814060c0780054178000640b06018301e007000640b05018301e0070ca3c0a03790301e008000640a030603c284a7000640a030603c00d97
  | 8, 0, 6 => 0xcbdd1e05018301e0080c814060c1483c001780c81406240603c002380c814060c07800461780ca3c0a03120301e0080ca3c0a030603c0017800064d6050603c002a700064e403120301e007000640a70018a41e0070c9c80a030603c002a800064e4030603c00177000640a030603c140070c8160a70018301e008000640a0c0780054a37000640aec018301e237000640a0c07aec002a7
  | 8, 0, 7 => 0x640a031203c00437000005c05018a41e006000640a030780086177000651e050182c1e007000b80a11018301e00700064060c078002eb770ca3ce405018301e0080c814f8030603c00178000640a8c018301e91700064060c078002e627000644a05018301e1470c8940a030603c00438000640b0c018301e00700000320501a641e3b60c8940a8c018301e0080000032050603c462a6
  | 8, 0, 8 => 0x64061f0603c00177000640a030603c00857000640a9a018301e0070ca3c0a030603c007380c8940a030612c1e0080c81518030603c0076800064e4050183c00437000003205018301e0a60ca484a05018301e008000640a030603c282a7000640a030603c004a7000640a030603c28cf70000032030603c2817600064060c07800861770c81518030603c002a80006518030603c00177
  | 8, 0, 9 => 0xc814060c0780054ba8000003205018301e4a60000032050183c28436000640a8c0183c00437000640a0c07800282a7000003205018301eac6000640a240603c002a700064e405018301e237000640a0c07800541770c814060c0780054888000b80a70018301e007000640a03120301e237000644a05120301e007000640a030603c46177000651e05018301e1470ca3c0a8c018301e008
  | 8, 0, 10 => 0xc81406240603c00178000b80a030603c00507000003205460301e91600064e0030603c00177000640a030603c007670c8940a030603c00918000640a8c018301e2370c9c80a030603c00c680c9c80a034c0301e008002905c05018301e00700065d405018301e0070c8940a70018301e008000640a030603c00cf7000003205380a41e00600064e4050603c002a700064060c0782800177
  | 8, 0, 11 => 0x640a0307800860e70c8940a030603c003b80ca3c0a70018301e008000640a7c018301e0070000032050603c282a60c8940a030602c1e0080c8940a034c8301e00800064060c0780122177000640a0c07800862a7000640a8c0603c002a7000b84a05018301e0070c81406240603c001480c814060c07800281780cba80a70018301e008000003205018301e9d6000640a03198301e007
  | 8, 0, 12 => 0xc814060c078002e62800064d605018301e00700064060c0780076177000640a030603d76007000640a030603c00b27000012a05018301e0060cbdce405018301e0080c81406990603c002a800064060c0583c001770006406990603c00177000640a030603c006e70000032030603c14176000b80a030603c002a7000005c030603c001760c9c80a03120301e0080c9c80a030603c00178
  | 8, 0, 13 => 0x32050192c1e006000640a03120301e147000644a03120301e0070c8940a030603c002a8000640a030603c28177000644a030603c001770c814060c07800861780c8151803120301e008000640aed018301e007000640aec018301e007001985c05018301e0070c81518030603c00178000640a0c0780054887000b91e05018301e007000640a700183c004370c814060c078002eb78
  | 8, 0, 14 => 0x640a030603c00c67000640a034c0301e0070c8940a030603c00238000651e05018301eac70c8951e05018301e00800064e405018301e1470c814061f0603c0017800064060c0780054177000005c050183c0043600000e205018301e006000640a70018301e2370c9c80a8c018301e008000640a0c0780054ba70cba84a05018301e00800064060c078002e977
  | 9, 0, 0 => 0xc814060c0780054e000c80c180f0005d832250280c180f0038640a030603c003b70c814060c0583c00e190280d320c07801c002e0280c180f0030640a030603c009170c814e0030603c00e000c814060c0785183205018301e0021b8640a8c018301e0070c9c80a030603c00e190280c180f00051c320501890180f0038640a030603c00177
  | 9, 0, 1 => 0x19028301e001530003205018301e236000640a030780086c190280c182907801c3205018301e0011b8651e05018301e007
  | 10, 0, 0 => 0x3205018301e006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc8ff27e4fff3ff8ff27fdfff3fff4007ffa000fc86087e4b008f80fe07c07fe0fc84007e4a000ac8bf25e4dff3fcc6497e4b308
  | 0, 1 => 0xac8bf25245c1228f0001c68000fc8fe07e4ffe0d70f1c639781cd704006392000fccffffe4fffffc84007e4a000ac80005e48000
  | 0, 2 => 0xbff8005ffffc8ff26207810d704007fda7e30339b681b4cf7fcc6407e4b30007f01f83b001cfff40063b2000f80fe06007800
  | 0, 3 => 0xd70fffe397ffffcc6407e4b300f8041ffc0201ff80fe07c4ffe3f80fe0604f803fc84007e4a000ffffff8020000fb3656fdb3317
  | 0, 4 => 0xffffff802001ffffff27fffff3ffffe07ffffe0f804007c02000fcc4007e4a00007fbe003fdfe0ac8bf2524dc13ac8bf25245cf3
  | 0, 5 => 0xfcc6ebfe4b7ebffffffe3b781cac8bf25e45ff2d406087e4b7ebd704e3e3927e307f01f83f801fd00f006007800033be001b5fe0
  | 0, 6 => 0xd70f1c7fdf81cfcc6497e4b008f80fe07c4ffe0ff0ffc7f97ffcd7ff1fe3ff81faffbffdffdfffac8bf25e4dc12fcc65ffe4b31f
  | 0, 7 => 0xd40f106207810d70f1c7f97ffcd70f106397810000bff9c4d81cd40608620300807f01f9ff87ffac8bffde4dffffc8ffa7e4fffb
  | 0, 8 => 0xac8be05e4dfe0f80fe07c07b00fff40063b27e3fc8ff27e4fff328f0e39c687e3f80fe07c07800fc84007e42000ac8bffd245c1f
  | 0, 9 => 0xac8bf25e4dff2fc86407e4b300d70f1fe39781fff8f1c7fdf81cd70f00639780003300001b000003700d81b000cfcc4007e4a300
  | 0, 10 => 0xaccbfb524dc1afcc4007e4a000fccdb6fe4ecf7fcc41ffe4a01fd0ff03e06f803d00f007c4ffe3a80be05c05fe00000001c487e3
  | 0, 11 => 0xffffe063b7800fcc6497e4b7eb0000001c48000ffcfffffdffffffffffffffb1cd40f1c620781cffffe07fff800ffcfff73dfc1e
  | 0, 12 => 0xbff800581cffffffffff81cffffffe3b7800fcc4007e4a00003301681b0017000be00005fe0fccfe07e4ffe0fff4007ffa7e3
  | 0, 13 => 0xffffff83b001c00001f800001fffffffe22781c0339a001b4ce0fff41ffffa01f07f00903f8008ffffffe3b7fffd00fffe007fff
  | 0, 14 => 0xfccffd7e4fffc03301681b0017ac8bf25245c120000001c4dfff0000e380007e3fff6497ffb308ffffffe223008ff0ffc7f97ffc
  | 0, 15 => 0xfff4097ffa008fcc4097e4a00828f0e01c687e0f80ffffc07ffffff4007ffa00028f0ff9c687fffcc6407e4b0000339b401b4cf4
  | 1, 0 => 0xfccffffe4fffff80fe07c07fe007fbff83fdfffd70f1c6397fff03391401b4814ffffff802581c28f0e39c68000ffffff8268008
  | 1, 1 => 0xffff1c7fff81cd70f1ee39781f04cbff824dffffccfe97e4ffe800001f9c487fffccfe97e4ffe8d70f1c639781c07f00003f8000
  | 1, 2 => 0xb1c000581cac8bf6d245c17ffffffe3b2000fcc6487e4b308d40fffe207fffffffe97ffffe8f806407c03300ffffffe027800
  | 1, 3 => 0x339b681b4814fc8ffffe47fff033bff81b5fffffffffe3b781f0339bf81b4cffff04007f92000ffcf5d7fdfb1cf806407c03300
  | 1, 4 => 0xfff4007fb200028f0e11c687e0000bf68005ff7ffffffffb7ffc07001c039001cd70f086397808000be90005fe8d7cf1d63df81c
  | 1, 5 => 0xd00f1c600781cffffffd26dc1afcc4e3fe4a7e3fcc6087e4b008fb3fe07db7fe0d7f40063fa000fcc6497e4b7ebd7ff1c63ff81c
  | 1, 6 => 0x2490001308f80fe07c07fe30000001c007e0d73f1ee3b781ff8ffe07c6ffe02800e01c007e0d00fe06007fe0ffffff8020000
  | 1, 7 => 0x1c487e0fccf5d7e4fb1cfccffffe4fb1c0000007fda7e3fff65ffffb31f04c0090248008d70fbee397cfffffda07ffece0
  | 1, 8 => 0x7c4ffe30009b68004cf7d70ffc6397ffcfcc64bfe4b30bac8bf3d245c13fcc6fffe4b7fff80fe07c07fe3fff6497ffb308
  | 1, 9 => 0x9a00004ce000000000004e3f80fe06007fe0fff64963b3008033bf681b5ff7533404adb23e5000bfc0005ffcfccffb7e4fffb
  | 1, 10 => 0xffffe07fb7fe0ffffffd265c1f0000000048003ffffff802001707f01f83f801cac8bf25245ff3d73f1c63b781cffffffffffffc
  | 1, 11 => 0x7f01f83f801c0000000000000ffffffe02781cff8ffff3d7c1f00000000007e3fff4e07ffa7e000f0038068003000bff9c4dfff
  | 1, 12 => 0xffc6497fdb308fff41ffffa01f07f01c03f801cff0fffff97fff0009bf8004cffffffff80200030000001fd87ffffffe963b7808
  | 1, 13 => 0xf80fe97c07fe8ffc4007fda000ff0f1c7f9781cfccfe07e4ffe0ffffffffb781cfffffc7fffffcfff416fffa017fcc6497e4b308
  | 1, 14 => 0xffff5d7fffb1cfff4007ffa000ffffffffffffcffff007fff800fff6497ffb308f80f007c07800fccfe9620780803300001b0000
  | 1, 15 => 0xfff6407ffb300000016800001703301f81b001fffffe87ffffe8f80ffffc07fff00f0000068000ffcf1c7fdf81c0009f78004ff7
  | 2, 0 => 0xffcf5d7fdfb1cff0fe07f97fe0ffcffd7fdfffc033bff81b5ffffff6087ffb0080000038000003ffffffffff800fccfe97e4fb08
  | 2, 1 => 0xf80ffc7c07ffcffffffffffb1cfccf497e4fb08fc0fe87e07fe80000ff80007fffccf087e4f808f80ff6fc07ff7fff41c7ffa01c
  | 2, 2 => 0x339b681b4cf7f80fe3fc07fe30000a280004e30030028020003ffffffffb7fe0f806497c03308fffffd7fffffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffffe7989277fc453fff8927ffc4530006080003108fa6fedfd07feca5989256fc453a5989256fc4531846490803308
  | 0, 1 => 0xa5989252c441238f0821c78443fffffffffffffc70f1c638793cc70810638401018476d8803bace7989277fc453a5989256fc453
  | 0, 2 => 0x76d8003bacffffffeb87bbcc7081077fc453e7b9b6f7fccf718400008000000590120280010fff8926b84010fa6fede907bac
  | 0, 3 => 0xc70f7de387bbc1846490803308fa68807d04440fa6fedfd7ffeffa6fede97fbaffff8927ffc453ffffff88002801dd65b0afb31b
  | 0, 4 => 0xffffff8800280fff8927ffc453ffffffffffffffa68807d04440184000080000005977f82fbbbfa5989252fc413a5989256fc453
  | 0, 5 => 0x1846698803388ffffffeb87bbca5989256c4452000608147b54bc70871e38429005901202f8013c20f0c610792ce7bffff7fffff
  | 0, 6 => 0xc70f1c77ffd7f1846490803308fa6fedfd7ffefe70f9c7787d7cc79f1e63ff93fa5989256fc453a5989256fc4531846490803308
  | 0, 7 => 0xc70f1c638793cc70f1c7787d7cc70810638401000076d947bfef000608000310805901216f8453a5989256fc453a59e9a56ff55b
  | 0, 8 => 0xa5989256fc453fa6fede907bacfff8926b84010e79f9e77ffd7f38f0e39c786c3fa6fedfd07fecfff8927fc4452a5989252c4412
  | 0, 9 => 0xa5989256fc4531846490803308c70f1c638793ce79f9e77ffd7fc70f1c638793ce7b89277fc45300000000000001840000800000
  | 0, 10 => 0xa5989252c4412bdd8925efc45318412488008a41840000800000c29f0e617f92fc20f0c757fd6fa0088054044400000001478443
  | 0, 11 => 0xffffffeb87bbc18464908033080000001478443df4f7deb87bbcffffffeb87bbc00070c000392cfffffffffffffe79f9e73c7d3e
  | 0, 12 => 0x76d8003bacfffffffffffffffffffeb87bbcfa68807d04440e7b89277fc45300076d8003bac18476d8803bacfff8927ffc453
  | 0, 13 => 0xffffff8a802900000000000000ffffff8803bace7b9b6f7fccf7fff8927ffc45305901202f8013ffffffeb87bbcc20f6de107bac
  | 0, 14 => 0x18476d8803bac05901202f8013e7b89277c4452000000147bd6f0000618000280fffedb7fff75bffffff8803388ff6ffdff87ffc
  | 0, 15 => 0xfff8927ffc453184000080000038f0e39c786c3fa6fedfd07fecfff8926b8401038f0e39c786c31846490803308e7b9b6f7fccf7
  | 1, 0 => 0xfa6fedfd07fec18476d8803bac05977f82fbbbfc70f1c638793ce7b99677fcc77ffffff8803bac38f0e39c786c3ffffff8800280
  | 1, 1 => 0xffff9e7fffd7fc70f1c638793c00076d8003bacfa6fedfd07fec000000147844318476d8803bace72f9c7787d7c05901202f8013
  | 1, 2 => 0x70c000392ca5989252c4412ffffffeb84290184649080330800076d8003bacfffffffffffff1846490803308ffffffe907bac
  | 1, 3 => 0xe7b9b6f7fccf7ffffffffc7ffee7bffff7fffffffffffeb87bbce7b9b6f7fccf7ff68907f84450df4f5d6b87b3cfa6ec97d07748
  | 1, 4 => 0xfff8927f8445038f0e39c786c300076d8003bacffffffff87ffc0500100280010c70f1c638793c00076d8003bacc70f1c638793c
  | 1, 5 => 0xc20f0c610792cffffffdac469218406188002801846080803108fffffffffffffc7981263fc0131846491c7b74bc79f1e63ff93f
  | 1, 6 => 0x6490003308fa6fedfd7ffef0000001400440c79f1e63ff93ffaffeffd7ffef3860e19c006c0c20f6de107bacfffffffd046c0
  | 1, 7 => 0x147844318474d0803b2c18476d8803bac00000077fc4531dd65b0afb31b0000000000000c70f3ce3879bcfff9b6fffccf7
  | 1, 8 => 0x757fd6f00012480008a4c70f7de387bbc1846490803308a5989252c44121846698803388fa6fedfd07fecfffedb6b87318
  | 1, 9 => 0xe229a4f504ce40000001478443fa6fede907bacfffedb6b87318e7bffff7fffff5a676dad3bbed00076d8003bacbddedb5eff75b
  | 1, 10 => 0xffffffff87ffcffffffdac46920000000078003ffffff88002800590120280010a5989252c4412e7bf9e77ffd7fffffffff87ffc
  | 1, 11 => 0x5901202f8013e228807504440ffffffe907bace79f9e73c7d3e0000000000000fff8f3fffc6d3009002007800300076d947bfef
  | 1, 12 => 0xff6ed97f877581dd0120af801305901202f8013ff6ffdff87ffc00012480008a4ffffff880028000000016f8453ffffffeb87bbc
  | 1, 13 => 0xfa6fedfd07fecff68907f84450ff6f9c7f87d7cfa6fedfd07fecffffffff87ffcffffffffffffffff8927ffc453fa6ec97d07748
  | 1, 14 => 0xffffdf7ffff7f1dd0120af8013fffffffffffffffff9e7fffd7f1dd65b0afb31bfa6f8c7d07d6cfa6fede907bac05901202f8013
  | 1, 15 => 0xfffedb7fff75b000000000000005901202f8013fffffffffffff18476d8803bac0090020078003ff6f9c7f87d7c0001658000aa4
  | 2, 0 => 0xff6fdd7f87f7cff6ffdff87ffcff6ffdff87ffc05977f82fbbbffffe9a7fff55b0000000000000ffffffffffffffa6fede907bac
  | 2, 1 => 0xfa6fedfd07fecffffffffffffffa6fcd7d07f6cfa6fedfd07fec0000618000280fa6f8c7d07d6cfa6fedfd07fecfff8927ffc453
  | 2, 2 => 0x5913682f88b7fa6fedfd07fec00002080000800090020078003ffffffff87ffc1846490803308fffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 279 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 279 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 279 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 279 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 9 0) :: stateWiresD n (ids >>> 9)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 9 0) :: stateWiresS n (ids >>> 9)
def SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresD (packed &&& 15) (packed >>> 4)
def SS (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWiresS (packed &&& 15) (packed >>> 4)
theorem stateWiresD_eq (n ids : Nat) :
    stateWiresD n ids = (stateWiresS n ids).map (fun w => (w, projBit r1sG w, projBit r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [stateWiresD, stateWiresS, wireSAt, wireDAt_eq, ih]
theorem SD_eq (s j : Nat) :
    SD s j = (SS s j).map (fun w => (w, projBit r1sG w, projBit r2sG w)) :=
  stateWiresD_eq _ _

def htAt (s i : Nat) : Nat := fld (HT s (i / 64)) 32 (i % 64)
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 6
  | 5 => 130
  | 6 => 1565
  | 7 => 3338
  | 8 => 920
  | 9 => 26
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb1aaf99f7a23937b565569694b25dc852673b0515abaa35
  | 5, 0 => 0x748cf1ba7436543e742eb04072efee706ecc040f6eb950a06ddb9c206d0bdb546cb49a696a86f53468e0a580664f3b04629b157c59cb486a5959086758727ab057e5ee8a571c8f8c56c7d03b560748a3502713244cd9966a4c67566747e77ec146f1d26745cde59144099f5043975f4d42d66a0842a9703d417580b93da9b5a73cf59fa73ab01a2e3685e4ed364ed47631141cab2fe2e1ef2fa5bdb12ec9e2292c81485d2ba4c67a2b897fad2b71c4462ab7904527818dc725abcb01247416072293605b20366b61195e22e11952ebd418c5d50c1585729013f01ae8137ddae5136ab43d12a909af1159d4ba108aeeb80963094b08f76f9904abf21601a597bc
  | 5, 1 => 0xf935c579f8dccd6ef5b8581af5a8de59f4f81ad3f2745928f0b89d84ef407ebbee83ca36eaf2ac1ce4f811cde425fbdde07fb20bdfc290e5df092518dae99239d65c1953d4bac528d4ab8b88d42dae60d41f4a06d0ed4be4cf449788cece8e61cd49be36cb9ab3f4c6922379c4260f7fc0ffc80ec0580c36be6e08c2baccb443b998c4bfb7c7f36eb7bad9f3b788151cb5a82bdcb231c619a9c0efc6a7fed1d9a5d47608a5623605a5475f40a4d51f3da4a48c63a4085f1fa206fcc4a194bcc19fcab4799ea52351993690b494844a3b90d1103a8eac0dda8d9d35cd8a6e633488b1978a876e90b48607b21b7fe4f69f7edf50347d4f84c87bbfe58a77c0c6b5
  | 5, 2 => 0xfdaddceffa210620
  | 6, 0 => 0xa0a894309d9187909cbd8f3098530af096402b7093441510919e0eb09160d5708fdd22408f5181c08c0717608bca65908b7e6e008a3276f081dc83408115f4d080051cd07e4a9e307965299077f2f390759b96b072b874506f342c506ee9b4806c31f2506413b62063c6eda0621752c05a604b2059b6dd30559f6f2053f3f98052fc39804f969c9047ba89b046d7023046348080462c48d040fa4b8040968980408676403f0acea03bea4b003964fc10306fda903054dce02bcfbc302a877cd02654c0e02269b28021e56b0021ba6ea0210f4fd020e60ea0209e460010d86f500ed34bb00c2068600b025d5009435a5007290450070e1f7005a1b3b0004c748
  | 6, 1 => 0x14767bb51466dce6142ee49b141b932f13df98121342e5c21332ed62132809e3131e1c0e1314e6bc12f1e78d12e8889912e0cab812d317d012af8717129113f0128df75a12848b391273ed72127163cf1260371311e8b21b114eabf8111518fd11069d7710ee821f10d2258510ae41411045e63b1007bf3e0fe10c4f0fc3ec950fb606520f8991300f7da4c20f39231c0f34d3a00f2141d90e8491f80e74341f0e5d2eee0e0e17ee0da501c20d53b7fd0d33482c0d2a11440d1e5f230d15eca50cd9f2bd0cd27a0b0cc079fc0c9149740c7df02d0c20b9970c1d13100c0e0fa50bc407a60b9248720b8a9cef0b767b320ae9ead70ab1918c0a5e03e80a0ee6d0
  | 6, 2 => 0x1e3cd9241e3282e01e14f4d51d9200e91d81e14b1d1344c51ce8298f1cde9f6c1c93954f1c0d9b1b1beae75f1b8980d91b663ed11b57eb781b0c27281afcd8c41ae554351a6c74531a3d01241a31cd941a1ec4f91a022d8d19d70d6819b9c86819b22bfc1958866019512e33194cd5cf19445574192018e918e437bf18deb52018bc796a18b71c4c185ae160184d71d41844b84d1832bcdd182be3b617e5a0ab17ba9f9317a35a4e17802805177c24c6174162a1172fd3b2170926b716fd1dd71667e11d1627738716265cc11603466915e07c9415cfbd3115bd3f7a1583c78415626a95154de7471544481d154397f6153dc90f1511a0eb150455d114efef79
  | 6, 3 => 0x2940513f291a0f6d2903dc6c28fc70ce28d5cdaf288899a1283b6c7a281db75227e61fe927ded557276c2b5826e26c0a2669b8892650bedf262343002611cae925ebf19e25d3e52425d0672025abcb012518cfdb2507082224fc96af24fc261124f1d08024d9cda7249f7c78248c1aa82467b604244c8a182422f1d423f98e63239a6c3522f57ec922d3c4e022c998b7223f99472235de7d219e0bb42158403b2152dc58212a2dcd2107245220b631d9209b5dd3208f40a4208a8efc20707e1c204c510f20151ca02005532c1fde28751f89363b1f85dd421f51e9131f4e0f841f49d1ce1f26fff91f25fa041efed4301efc13d11e737ab11e6218d31e5481c8
  | 6, 4 => 0x346b312a345aaac033e1110033b9eedc3399f6cd33888b013361f7bb32ddcc2d32d50537327c122b323e98dc323280b5322057b63204226431e3d66131e38280318e66b1312d43a030b17a1b3097aa4630949c33305a772d300d79e52fcf65772fa9f1c02f3aa9432f1607bd2ee5b6912ecfc2c92eb2dd152ea97e682e5e27602e3985da2e1cad032e0e51102df8d6522da44ca62d809b482d4c81332d342c0e2c6ef2492c5c53912c42e6152c37b6d92c2b6e492c17a89a2bffbc0d2bedc5d12be333822ba9801e2ba5ffb52ba4083a2b95bcd92b64e5b42b5517142b4fd7bb2b3bb7212ae314292aca8dd62ac03f6a2aa6546e298fc0a2296ea1c22944b2c8
  | 6, 5 => 0x3f6614333f313b653f304adc3f2a9de83f1c86963f110b7e3f09ad753eb0c1813e0cd42e3dfa75a93df62ce23df477883dd77d223d7b1e3a3d72ef833d6e69073d6089e83d4347843cc117773cb986ea3cb2764d3c39c1333c2d61af3c2cd2ad3c2711a63bff45a43bf6c37b3b94b6c23b6c4b153b5fa8223b1c0a203b0201683a3478ea39feb07539b8823c39638b1939433a053937d6c93919124339064a1c38fe4cb038e746f338d9e5403852837137bc3fd6377426f13707cb0e36fa515836f1136136e034f836d19d7636c3c4c136c385b33673c79736487ed23613139a3606505535ffd426354e163835243bb134d260d134c839b734ab5128346f611e
  | 6, 6 => 0x482c4a44480017ee479802514720edb846d32f2046d1e664468edb51466fa6fb460b9dc44605e43e45c9a08d45851b11457c4cbc4576199945701e224562d123453e2f9d452096ef451a7cea4510874b45068e9244fb78d844f8955f44a561de449179a44459c9ea443a685d442ee19f440a4019440220f243fd0e7e439183e8438f4b5b4347581b42e842e442dca33342cc56ad42c1a837427645f24272e4f14263215c421a5f734215edb141c528a941b6d14d417ae7e7417a81cf4146673b4144e7c74126cadd40d7d71340c3c31e407fce1b40588873404ef6f64042a65f40425019403cf04a403bbcda3fda6fd23fa772313fa643233f88eb193f6dd618
  | 6, 7 => 0x5354f414532cafce53259f3153218092528a2a085270ddc651f8409251aa092351a3b2295199ffc25121476d510603ca50fe79e350dedbc950b556d9508cbf0e5016fbb1500ea8604febf7a64f6cc3c04f6b3f0c4f0f6ed34f05316f4f020d204ecfc5f04ea16e8d4e9dff4c4e94ed784e838fd64ddb7f4f4dce1d9c4d9fd5054d7af3f24d71801b4d555fce4d2bfa004ca413f14c8feaa74bda912e4bca463a4badd6034b75e4614b5e985e4af061974ae3c8134ac786c94a7aac174a7417134a38277a4a2cd7f34a08c08b49fa893f49bc721349b1cb3f49b01b6449a7c1914935818e490936b048edb7da48d3e51748b8d124487a16f5486cdb3f4853cb65
  | 6, 8 => 0x5b986cfc5b918d425b7022045b6ea1bc5b1f759f5b05a8065ac80da45ac27ea65a10f81859f1f42c59da3fd859d4c8e159d2d77959c795e659bac594599cb523593d0b12592806d5591e134458f0143e58cfd9aa58cda01a58c3b61b58bbf83a58ad7c3858a80bfb589f8803589c986a589a75f95854f0e25833db9b57ea286257c6b47557a2a9af579cd06d57929eba57625e225753e29c56fffef356ffb0bc56f0182e56ef620a56e1caf9569f21ff566601ad561a9b1555f9596f55e2ecc055bc39d15543ae7054a4adff548c73c15450ff46541f3e45541e5312541c9f6853f55cfb53dcb18553cecfb753c4a74b53c0ba3b53bd218c5399b7d8536b4792
  | 6, 9 => 0x67bb5db4678d9d6d6784fc90673687f36713a8e766e251d466427f57663403d1661467a1660f413f65bb599a658aa988655a28e4652e42d265183f5d6516ca0264f962ba64f695af64f136d364d7415364abb7b66466010e645276e9644ea83363e4a918631bf0d662f8dd4d62c357116277bbc6626ec2d1624971db62299b6f6202b90e61fa758c61ede056616ac2cf6124e7fc60c081b760bfaecc606b975a605b2b8a5fc3552a5fc161c85f3c4d2a5f15ed155efb466b5ed9f0ef5e4747455e3df8dd5e177c725e0dea5f5e024b5d5ded4f685dbdf6595dba89105cc5568a5c6b942e5c3e63be5c2e951a5c15f9f25beff7175bdd61fb5bc4aaa55ba1841c
  | 6, 10 => 0x74297a2b7382772d736aa94c730f59907290aa7e72789a297230cf93714c7df67117d2fb70eaa68670c7a0b87099c0fc70831ef8705f5303704ec5fd7049e716702301eb701232276fc4dd036f04afa16edb5e3f6ea51c1e6e9abab86e90ed7f6e89a2ed6e8844836e7a3c296e71bbce6e4d7f436e2be68c6e1699fc6e0c1b7a6df541d96dbbb01d6d6785706d1a228a6cca8c826cb85a716c5fe3526c5be4026ba6f3a76b9566016b8d89506b565c8f6af3fd5d6addaf2e6acdffe96accfe026a7b4da16a71ae776a63b38269ee3be669904ec96958d6f5695166ce68d19aa368aef2626867a1fd686695f6684c19ca684aa46f68388388682a7e9e680aa959
  | 6, 11 => 0x7f9abe7f7f538f417f3b53057f3a23707f3a0b917f21c20d7ed66e1b7ec07d7c7e75462a7e5603c37dd96eef7db252927d9c1f637d88ebb87d821d527d5f99567ce323287c9ef2437c3f30e87c0d7a897be36d2d7b5eaecb7b2200327b1d18be7aff69337aa91db47a3b041a7a3358977a1f36da7a0ea6207a05872a79fdd04879d2660a79bc3e8279b1332779951c5e797ec5f378c7d28f78b9448078b8f9af788e10b177fa1e6777efbb2077ece16177dd4cf077c0247b7759959377201f10770b405c76fe404b76f53fc176b8477b766f3366764d3db5764600d876348aac75e576d975aa92f9759b124f75851f427564aa00755855c574c0c99e744808d7
  | 6, 12 => 0x895094e7890431a988f8263188f60aff88962c618879364a8876af89886ff63f88568be88854ba8e88517374883f3447881b8728880cb055880a2c0887a97885876bff368755af5187544a80872cb61a8709e42c86efc89886ed73f58651ea64864aef5b85c7fbf28577c56c856ebf55852fb6eb850ad51384fccbd184f7b41884be32678481453e840a25c383c2f87283c0cc088391dc12833bb76a8305193682d9998882d742e7829b46c18293ae6982872eca824d9224823ed4a48232a1da820ee62a81c8264481af303a81a2ea9a819a9741817a2bf78158eba3812fb451811cd52780ad4d148098640b800f65b27ff97e927ff7f4307fd9ddf77fa72fe4
  | 6, 13 => 0x90666e9d8fd95b078f96905d8f8cf8c18f35e3838f346e288f25f2388ecd6c348ea56b838e8215908e7991498e631dc28e4d33fc8e4808c18e33b0768e17e3008e0efdad8e08c0998e03f8898df28d768de547768d8e29818d7dfcb68d75ef438d732fd38d41dc4f8d39a8e78d3569708d33683c8d0c06738cb0b1d48c975b468c95f86c8c9370cc8c7cdeed8c6f10078c69bbbb8c6666178c3abc918c29e56c8c1aebb88c0d9eb98bef6abf8be05f688bad3c568b8a364b8b51471b8b0edeac8b0e7c6c8ab73a4d8aac61b28a51a20b8a34f76c8a1446ca89f5a01189ec5be189ea70d589e658ee89d1530789b4e2d089aa9f0d898597d3896d619189551f39
  | 6, 14 => 0x9afbccdc9a877f1b9a7fdb819a799d4d9a33f4ec9a302d7399e4e11999d170c599c3384d99b00c5c998bcfd1998a4227994a6c089866fc849833b312981ff62797c62c3f977d6f6697671d16975a5c00970ccba4970c4eff96d9a76596d21b799690845b964a160996328e8396053d6d95e9fdcf95e01ff195afe36595ad3475957c5d5095595f759548cce295466c8e94cbfea8947c9c0f94759ec39473ecf69435a3179408e63193c447439389df11936aade5934585a69341a8b0933cb47192cbedfb92bc52fb926c2e94924136cc920b950d91a8031e918903859180cfe59172545f91114303910ff31c90e6478390bef59590b6a5ec90a0b2bf90908629
  | 6, 15 => 0xa4380f10a41b9ed9a3d4b2c8a3d30b34a3b6c64ca34d2f04a302d237a25de1cfa209c29ca206e277a1ede7eea17d820ea172db3aa15f0396a13850a7a124cdd3a0f7ac94a0db3c5da0bc2fc3a07fa0c0a01dc7f1a01298b5a005cb279ff0b7bf9fda9dc89fae04fb9fa2c3689f77e2a59f658dd49f20049d9f1e0d229f1cbacd9ee9d86d9e931d489e5b71c59e557a9b9e3aa6299e13f99a9dccd3d09dc555e49d9378249d8109d89d7dd7319d58209d9d3144c29d2cf5e09d17d2b79cdd57e49cd35f659cca8f8c9cc568ab9cbc88d39c7f14889c4e73b99c21965f9c18e74f9c14b9b19bf366759beff19a9bcb50149bbf1e349ba24f159b43e1749b22a735
  | 6, 16 => 0xb01a55f8b00d08f9aff4eb96af59bff8af4055a1aeda26dcaea6682eae6945c9ae5bdaf2ae3f6de7ae167fd3ae0cdd0dad70f268ad2f0939ad2179d5ad11b575acf41acfacb1c5abac52e601ac2d654dac269518ac251fbdac0f3153abec032cab4b1828aae27cdbaad1c331aab832bfaa939139aa594a4daa4de195a9cf7115a9a6ff6fa9918966a93db95ba8fc3611a8d40acfa8d110fda8afd1fca8173dbba7b7986ea77d099ca73d8527a6b8ae09a69b8c75a6732502a66e22c0a65e8d11a65d0880a65100f2a63fc380a61e19b4a5e6c3aaa5d48868a5beb83da59c8f4aa59bae65a59a5c9ea58f2d97a54756e0a49a2a1aa4957472a465423ca4492f2f
  | 6, 17 => 0xba3a6a6dba04a7adb9a5f130b992b0d2b985dfeab9720104b968386bb960946db94ed2d9b94bc580b93f254eb931e345b92367bfb8fd3c4fb86a5815b8638784b7ce4b1fb7448e92b711908ab706f85db6a2ce3ab69b00eab6524e56b64914d8b624ef48b5ca921fb5a00a85b58891e4b57aa20cb56e1a6fb53fea7ab53f2d91b51cb200b4e7689db464d06fb45c0315b451dbfbb43676bfb428acc5b3fd7d39b3dede22b397efb0b3817822b342b2f2b32fb1b7b31bb3a3b313af25b306b198b3057fc4b2eb5cb3b23c0f82b23b10d4b22b98efb226b871b1f8a51bb172093db156f43cb0f6d6e5b0d85930b0b62913b055545bb04cdbf9b03ee8f2b03b1c5f
  | 6, 18 => 0xc65c1a7fc651fd7ac648a7b3c5fed3c6c5fd5e6bc5ed7270c563420fc5279357c50ebd55c504673ac4acc54ec446ecf9c3bd291ec39dec5dc35cc5f7c2e8a3d7c2ca8801c2c7f9edc280cf99c269748dc2251588c20c70eec1a401b7c18412e0c12112dbc1013618c0eb8503c0baaddec062b7e1c04647aac016319cc00e8619bffa645cbfd6ef77bfb4c96abf959683bf641216bf0b4f8cbefb371cbef7940cbebd2cbbbeaf295cbe9d36e3be97aef7be6b8a5fbe6af211be3171bfbe157f68bdbb223fbdb384d5bda0729abd468718bd26375dbd002e2abcb9ba57bc9374fdbc43292ebc25167abc0fb82ebbc11bc5bbc0a45bbb679313bb52c56dbb104ae0
  | 6, 19 => 0xcff51fcecfe19cc8cfe16f01cfd2e0f4cfbaa6b6cf901052cf686a74cf2bc269cf20ac13cf09ade3ce8baf64ce66d355ce5414dace2f7354cde62272cdb8af35cd8addbacd87a9aacd57bfe0cd5444c0cd4ecdc9cd454d52cd1965c0ccd30d4fccd08d63cccaf61accc8a177ccc3f35dcc5f261ccc310736cc22a61bcc04b981cbc12d58cbb7367dcba32974cb95364ecb7cfc10cb399648cb125e8bcad7f953ca7a03dbca5bcfe1ca3ca9a8ca033113c9ae63aec9a27740c9683370c9461457c9334e56c91612c3c8e78e7bc88154a6c87c2e76c82d8d10c81b0919c81ab1dac8049f71c803b939c7a20538c775c4c3c746adbac74331a1c70ef804c696a34b
  | 6, 20 => 0xdaf15fd8daaa5aaddaa72c2ada6f14d9da5d1d45da5c56bcd9d2bb3ad9c41f97d8ef46a9d8db0facd849406ad84478a3d7fb8f7bd7f350d7d7c82b1cd7a9b432d7852006d74d81e1d73f1e14d7157fbbd70f5b39d6f1cd1ad69bf862d66bb3abd668ec25d65a4e6ed637c657d5ceae93d5770bd0d5311848d500d448d4c5cf4fd47b5316d4516868d41e9489d407d342d3e818efd3e03706d3d6fe7ad3cdbaf8d3cd8a4ad322a289d31763fcd307d862d2a8ccf0d296c2e8d24da9f0d234e1e1d22b417fd215ea13d2060146d1f6193ad1ef9de2d1e8cc3bd1bb8cead187ef47d1634dc1d11d8dfbd0f5a816d0d9c70fd090c928d057ae8ed02ccf8dd00460ba
  | 6, 21 => 0xe4e0626de4dedcabe49d4e8ee487eb4ee487671ee47a31cfe477a166e46e6d7de4369f47e415d3abe3fad28ee3a38410e3698546e3637c56e33547fde3251d17e323f28de321434ce2bb8fdbe2a3559de2a0962de255be3be2365bffe1543bd1e1243426e11b1878e0f038aee0b33483e085743ce037bf84e01030f2dff8b2e5dff5399edf6e9d26df66fd53df656fa9df3a5626df2bdaa0defd89bbdeddbc76de9ac7ebde97a1d0de8cccf6de8c8882de47c452de3c6f9dde1ffadade11eaacdda74285dd9222c5dd8220e8dd0de31fdd051a5bdcab40e7dc94a378dc646bc5dc28f74adc26fba6dc25864bdbe1a6e5dbc2de32db43f8d2db348cf7db206c59
  | 6, 22 => 0xef0000a9eefb3363eeac3e7fee98d65eee8616aeee807901ee641d8eee5c720bee27d732eddb106dedbec94bedad47e6eda12feceda0f261ed9cfb6ded9737daed85d972ed817abded457e97ed36436aec93db8bec795862ec495042ec452a34ec188f66eb5784eaeb2a1bd1ea5b84bfea4a6865ea406fbee9dc9f68e9d26d90e9416cbae93f8bdce92497e1e9153832e90e2795e8ff242ae8d43773e8b3ca6ce872ec00e84aa5bde833238ee8306731e7e9b955e79994eee78a6a66e769929de74e08bce707d935e6fffb55e6c7642de6b669dfe6667b7ee659a265e622b03be5fbf257e5a257bde5942674e593d4f7e591e677e53483b0e51701ade5161fbd
  | 6, 23 => 0xfbe9fb27fbc8f2cffbb1756ffb9da73cfb95c2c3fb7e674cfb55cf8efb3b3221fa861961fa373097fa1e92c0fa0c6c42f9c29f3df992a896f99296a9f990ef44f9551d5af8efcafff8e6dd18f88dcc4bf87a955ef871b900f84d8d98f84d177af81b6119f7f56088f7d668baf78b4829f77c0b91f763aa46f6aae868f652342df643883df63e06d8f620701af5eff12af5b0f3b4f55e5ab5f524d58ef523d162f4998b8ef496da0ff45021a5f42fcfa9f3c083a2f36d449cf3680c83f35ff75ef30c1971f28ea713f28cf32df25caa9ef1de0d09f1c730aef1bfa95ef1ad0982f0f8af2bf0f66ff4f0d0d5daf0bdaa5df0855d1ef07a3eabf0666760ef259376
  | 6, 24 => 0xffec1097ffc4d965ffabe410ff96f8aeff66f526ff3ea0c1ff0227e5fefe9541febec9c8fe7251e8fe6d518cfe65b9b5fe3eb506fe14e5bbfdff4974fdf838d7fdddfc44fdbc5e20fd8e4bb2fd300115fd0fc4aafcf592d8fcc34916fc697111fc5f3921fc4ad81bfc331153fc2b9c72fbfc1191
  | 7, 0 => 0x5406a460531dfde052fb64a0527ddff0503086d047e8d15046cf47e0441dcb70438fa7d043137f1042978390402104d03b5ab9d03acc1d5039588ff03887dd80381f223036355ec0361e5ad035cac77034763950342ee7a033e35840335143e0312e37b02f5fddb02e42d5302a7a99602a2564e0294dda5027dd2a4027cdd0e0259961902463e470244bc38023e56a50233d5140229321f02183250020a349501d1256801cdedf301c20da901be086c01b60d1501b19fba018c5de9016d7b82015f4010013f6c9a012f02e40121f5f800f5391200ed34bb00c4fc6300b36277005285830045ce3a002526510020f43c001c45a1001528ba000aa7fb00053ce1
  | 7, 1 => 0xa51d1c70a0f27a80a0a89430a01adfb099f57860993718c097f4255097b206e09691cef096402b7093426e0092d9a5f090422d808f222b908dc447b08cf9c3008c0717608c04d1d08a584ed0889983b083591010830b99c07f6a0f707ebd36a07e60fd707cf1bbc07c6446507b67af807b2b3c607a1618d07a09209074e4c28074a9e190749dc20074179360735b00806e0c14b06e09c4206d1977a06d133fa06b6b95906a9d42c06a8a87706a5aa5d06a32aa506858b010674bcee0644efc80620bd3c0613f4820612365d0611eb7305d8cb2a05b78e4a05b2eac505ab6a77059e4933058f39b4057fe0da056f8ba10563a45b0561ace0054815c90544cdf6
  | 7, 2 => 0xe86711a0e68f5ce0e58868a0e5684bd0e2eaff00dfa82c30df9e0690df8e8330de1a62b0db338d30da7e5380da221a50d7b28520d3f58fe0d3a1d900d37803a0d1a20270d186e1f0d16ec7b0d1077030d0b05da0cdeecc20cd494d50cd3e9650cc6f0a90c9328990c76b2fc0c7515ce0c6b776b0c6a8ec00c4eb6810c3025590c2d1daa0c2225300c1b94cd0c10da480c00178c0bdcd57b0bd79f820bb355150bac83940ba127260b84f8cb0b7a8be00b678fe90b619aaf0b2ec5a40b236e970b0d776e0af203cc0af1588d0ae68dfb0ad1e5480aca6ef00ab15ee20aa4f3ca0aa0e59a0a9cd3050a9410810a6fa3900a668a080a61674a0a5e03e80a53ac4d
  | 7, 3 => 0x12ca7d2a12c399d1128628ed1280b1f6126f0f31125ba4821238304e122391de121c126e1210281711f4ba6d11c9fc5911ad2124119dd04e1194d57e1168de381165c3021158bc8d1149f2221148cdc711428062113fcc38113f5acc11369dae112b6c90112b0575111de44b1105561310f7dc1910f31c5810ee709e10d2258510ac20cd10a91506109959ad1098793310873aff1073336b106e2b61105cb2961055315d10449474103e1b851012c72f0fedeeb70fe6c67b0fda3c340fa1b6220f9362740f8fbf640f8f22d10f88b3880f7d0cdf0f5e8c8c0f549abe0f39231c0f243d870eedf3a90eed89e40ee047db0edabba70ed4b88e0ec4bc360eb3ce75
  | 7, 4 => 0x1880e9fc186e6627182077a418054bf517f0077617dd0a3d17ce3e9517bee38a17bc20f017a485a01783a8181769b970176707ad1747ce40172867e7170706f516a0d74d1682538b167ebc1d1673e5761656f99b16272e141609134215e3d4b915dc7c8415d61f6415c20c21159e41e5159c89ed1583c7841578ae8c156233bb15554fd015522f70154ef378152b3c711511f02a15071ac814ef4e2314e8b4e814e6bfac14c1c47914aa2e4d14a6a65a149d60bf149a4ea114701acc145290401445250914393080140640e713fda563139f5f97138f94061357233a134279a91335f19a1332ca0113315a4f132809e3131cc85013181fe312f1e78d12dd98a1
  | 7, 5 => 0x1cf95bda1cdb8b601ca711891c9476741c9385c61c92106b1c88066d1c8242da1c7c34b81c7962b61c4e0fb71c35b3981c3591581c166f5f1c02e4e51bfb65241bf4b44a1bd392571bbb453c1bb7adc21b8f4bc21b8240731b78160c1b77905d1b67bfdb1b50f3c41b5005df1b3926621b23c71b1afbfcb51af7262a1ac45ac51ac426e21ab687241ab5af4c1a957bb91a939d131a3c6d051a39cc121a347cf11a1c165b1a0a201f1a0397ba19e6935f19d70d6819b9c86819b05df4198f68de196c97d419693037196926bf19610523194cdfe9191694321900f9ac19006e1d18f5929718da7e6718baa09918b922f518b3347118b26e221893c35118917f94
  | 7, 6 => 0x225dc316225735b92254b62c223fc74c2222d2642212b4e321ff0c2e21fcd0dd21f0ebfc21e938f621e1002321da66e821d2836121bffba7219084bb216cd56f2161cccc213b82992119360620f8ee5d20f7268520f4c25f20dc7ec920ca4b5d20c4fae520b14afe20a238c7208bba5d2079f9a7207298f2202a01302029d5db200eb3ab1ff0e4ee1fd910571fcf4aa11fce61ce1fce16b31fc846b61fc3edc11fc1b3651fbbe0da1fa76a351f9138c41f89363b1ed3372d1e68ac181e5db8e11e4bc8191e3469b11e2fd7221e0cf3d91e0c97d61e0058df1dfb45261de527be1da1c6791d7722761d64beba1d6292551d2535041d0c61251cfe81b51cf9bf5a
  | 7, 7 => 0x2628889526230e0926181ab62613f6fd26099ed525f5829225f197ff25ee89d425e2d44e25d9f48e25d1910e25c5d19325c2904225bbaabe25b7586925b6ee0d25b515bc25a22a7f25836aef2579079a25714c4125613c1525438452252e6d2425271dcb2525ce5d2521c3b824fa450124f506d224d0f92424bff095248e50e924877c362467abd62461748c245dbecd245634cc2430e173242a74e02422aaa323f4b53323efb98523c6e0e123b8e5ec23b0b50723aa133923a12dde2380f5722379a87f23763cf22370825c235f781b2343ced9234095ff2305e8be23023c3b22fb216722eebb1f22dbc8ec22d3c4e022cfb36122c9c1cc22ae156b228313a0
  | 7, 8 => 0x2ad1ccd52ad101ba2ac5b9242ac3caa42abf74ef2a8854e22a7f6c962a71985b2a389bcb2a20277c2a1cd3222a12469a2a003ae829ebfa5729d523c129c9cb4929c9501129c2baac29ac15fc297f4b1a297019d629688374296764912959a0af29314a1e291a0f6d2902148e28e7b6a528c3c87b28b2e1ea28acf73c289b7f93289b69732885da4d28535afb285080302841347c281e7a94281cdb432808d69927edaeb527ded55727d27a5a27cf6e9327c93ad127a7040627a2b1ad279e4730279df26827872db9277bf744273c4f3c2730f4cd2726dd47271aa6fe26be4e0926bcb7da26af230126a14b5a2691dff62688f48d26861ffe267ee6c02652ef7a
  | 7, 9 => 0x306bc8b9306461c73062345c3051d11d304cf6a4304a722b303247ff302f8f99302c87ea301414053012e409300d79e52fd90f922fc216982f94bfb42f89bd162f7e31ac2f76da822f6d227a2f6827ca2f4cd03b2f3aa9432f2664432f15f2d72f1482242f0cc4032ee197fb2eb8e1fc2ea15e5e2ea07b222e93b2902e8270162e7ade792e65c3952e5fbd242e43c3c12e400bc22e0b2f292de3d37c2ddbe4da2dca65fb2dadc47c2da2fbfc2d9c7f642d7eac952d35760e2d0065ab2cddb00c2cdc123b2cd9989b2ccdb47e2cbfb75d2cb128462caa7b6b2ca651be2c3331482c313b222bdc242a2bc669c52b6ae73c2b3cb1062b3bdd772b2189222aeff123
  | 7, 10 => 0x3532e67c350e8d4335017f8434fea1b034f6108234d1c21a34d0c55034c3851934be4ea334b3dda734aeaf2434ae4d7b3457b9423451beab34321a27340559ee3401e4ed33c1281c33ae28583390368433888b013382f62c3382e6dd33746944337098c033536a9733513a603344a17a333fecef332996293324910933036e7132f5b1f632d2d68e32c69f3432c4a66332a701173292c57c326f2842325d2ca931eb022d31e36d1c31dc9a3631da1a7e31bfd6e131b64a83319fb83d317dda3a3152907e313272c43131c3993117d85f311656bb3107d3ae30f28d1230ecf62730ec4ec230dec58c30d3ff1530d17f8130c6be6930bda39930b6d0b3308f3f3f
  | 7, 11 => 0x3b22fa393b1fa0fa3b1c0a203af3c39b3af3b0173af2e1f13aefc9ab3aeab5b93aaffb383aa128873aa0418d3a92f0d43a90bd393a8e31643a7d2b673a55b58f3a1fbb533a1a9e3839f2dbb639f21f0339ad638a394c3ca83946c71738f9f1d038f267cf38c12eb938a640f038879a0738495668382d8f7737c08b4037b2cada37ad3d8f37808de0375cfd2437505abd37460a903735bf5a3705812c36fc90e836f914db36f1a5a336f03f6536d7b87036d40a5d36b4cbc036936f683660717436586b76362670f83622fc1e361a5810360a8ed035d968a535ac22d835a4da96358ad93f3575458e3565de74355f5546353ffe89353f367835389f973537df6e
  | 7, 12 => 0x401b48294008e56c3fe11e263fdd96333fc6f07c3fc308d13fbefea83fbcee743fbcbaf63fbb12fc3fad42e13faa646c3fa021c53f9ec7003f5b35893f5076ed3f4ed7c93f4469d73f313b653f1d2e5c3eecfcd43ee60e733ed51f1c3ec683df3eb68e013e695c5c3e51fe3b3e4888b93e362a513e294fff3e2424c43e19f81b3e098a5f3ded95d93dccbcab3daf55993d4d45463d4d40833d43831d3d1fd1763d0e653e3d084ce73d0508da3cf4fcd73ce410fd3cc27f323ca51e343c7eb0e93c7bdb083c6977bf3c4b2c0a3c3c2a323c2ecbf23c2e28d93c2865463c1fe1e43bf311ba3bed95723bece3b13bbb8b303ba453603b901f663b5254473b434450
  | 7, 13 => 0x453591d245303bb24519a0db4516992c4515fded450f793e44e281d044b0b53e44ad38f34489c9a3446609b64458f2cf444f36134430796e442d00d143e9f3ef43dfd7f743dc1dad43ce667f43aa95c643a6d47543a55600435368dd434f2296433fa33f430a153a42f9159c42f438a742e4851042e11d4e42d9292c42a809fe42a5c7fd42a5c751429e50b94266f78e425044cd424b72b24222f01b41d3439141c5b64e41be98b941a9c89f4191a7134183d824415e1ded415b109441513a64414e70624118691c40f9299a40e6327b40e06b1a40ba3bb340a843404099c03b408da2ff4081e884407b21bb407151684044fb024042a65f402a8e5740294c4b
  | 7, 14 => 0x4a2947ba4a23df284a21983549ec05f449e5b89349b1cb3f49a68b814994a8ba494f19304941ca844922911748acad09488dbb294877cc9e4860daab485e2aaa4852601f4843e7c54834c39b48335e004830af3348304bb3481d829d4815a6f347e1b50647c0936847989971478ccd3c477912bf47730c86475ea2df4747bfe0474062884740003f473bc88d473a79e0473a6d92470c6477470a8230470a306646c7d16746a5aa934687337a466cb1ec466217a946373f9e462ee210460067fd45f4d7b245e12de845de9edc45bf65e745be105745bd00e6458feefb458c1b08457ce10245701e22456621344562d1234561370c455e91504559b20f454de4cd
  | 7, 15 => 0x4eef5b634ed160d14eae91df4ead11134e94fe3a4e8393474e8225634e7e23dd4e6f394b4e6e8bcf4e5d1adb4e5aaf8b4e47f1844e3c11704e2ff7f04e2131124e142ea64e10be834df19fb44deb64974dd9ec3c4da171e74d816bcf4d7c1ea04d10dd8a4ce720e54cd1a6274cc3be474cacc4fc4ca53e9f4ca0b7c64c93aeed4c7de44c4c3d8b974c1de4d44bfbeabe4bf1bf454bef9b8c4bd03a0b4bce73ae4bc432324bb6a0f34bb0e9804bafb81c4b92cec84b7ab7724b6826694b60c7774b60c5b44b5b0e5c4b0d0d604ade5a0e4adc05874acf5bef4acd49174ac786c94ac75fab4abb17904aaeca474a874bd04a6e38ab4a5e652c4a4cd7ba4a30c471
  | 7, 16 => 0x548cc5b5547d825454768c9854617bf9545e03ba5450ff46544daeb95431b23f542a9fec53ed427d53c3f8a453aba0db53a98b995396465d538a35da536cf03a535d66b75301942652f39ba152f219fd52e1023b52df749152afc25752ac68a252a402e8528cf08452859c2a528577355281da565270ec6c52504350524b30b652368d0152277d2d52267abf52169865520b52db52084b2c51df0e1951d37fe351bb968e519b593a5199ffc2517cb2de5170136451529dc4513f899f512fe88d5109f32650fc017750f4e59f50ea8c8450e104eb50a7d0d150a59c7250903fbe503e3f225013ea85500ea8604fb801f14f8a52cf4f5a6fd74f467ef94f441adf
  | 7, 17 => 0x5945333959213d7c591f80e659166efa590f36fe590cacf05903098258f9f4ac58ec85ee58eb419658c7437a58c2ef5958a7d39958a7c81058a0143c58871ddb5874c9ef586da435585d731c5813abce57e16b4457bcb2af57b0a42f57921b40578fd8935782c3ec578136a3577c15f45778fdd057682afb571af9ba571a96485718f8f756fd599e56fb2fd856f51c3656ed1c7b56c33a9c56bb660a56b526e656ae68fc56a8a9fb569f21ff569e151f56590b95563e300a563881a456381351561a9b15560409b255f262bd55e33adc55ca7c5c55af346c556115e65529dc4955283ab7550f9dbf55073dee5500c4df54faefe554bb755d54b63af354b5b6ac
  | 7, 18 => 0x5df313235dee6b6b5de8537e5dba74a65db26f455d97f1e35d70d1435d45a2725d42352f5d40b4285d37c7f85d1a5cf55d1784d85d05a0265cff8ca15c8704475c8580145c8048ac5c7c04cf5c7765665c53f51c5c46243c5c195b395bf745775bf493725be538835bc4aaa55b8b47325b799ad45b5957b45b5840ee5b2fc81f5b26af105b1760205b0631845b04eb6c5aef23a75acbaf8d5aca5d735ac8756d5ab8a9c85aa977295a9cf1fb5a910ab55a7eec075a7a003d5a79a54a5a762c4a5a757c235a6ea6af5a6a0df85a64b4d15a5f46385a4b484e5a306ec75a2e99a55a20f6e859fda14059e3c8af59d8d2e5599f20be599cb5235967cb1f595afd91
  | 7, 19 => 0x6390d3ff6374814a63589d116336422f632afeaa62d575d962d4ecdc62c46bf96271ccbe6245d479622d9ae5622d0e096226436762125aeb62102443620a527061f7222a61db2acb61a2505e61727cfb614941da611c84f46117005561113cc2610ca9786107f61660fd5a8260f8d64660ea5ac060e5b79460d3573560a42f02608f0109607ce25b605c2bfe603482b5602ebcf1602bde88601d50b96016a8c96015d01a6013f455600de07360017eb05ff7d54a5fdec53c5fc3552a5f7741105f734c1e5f66e6445f6459b65f48864b5f300e235f1912f05f13a1b05f084a655ee9bd685ed0c0195eca5fea5e4694005e2bef145e1f89135e10994d5e053f7f
  | 7, 20 => 0x689777d86877967c6873589668377a74680afefb6802b2e767e36ec267d44f0c67c0882367adb0e3679b29296799124b6795492f67729a9d6772202d676cef0a676bb23d67209e4366f87fdc66dcb78966cfefe166b9814166a578df668c7880668c777e6684cbfb6684c0856678e4496643ec19664278a86608c4136606f81565f1537665df9c0165d5f46765af630c659ce0e7659a5792658297b7656b230a655c4e5a654135966539ae466511e6c664ec927f64e74bbb64df374764b7c16f64a612bc6493563e6483cd406459fc4764581fd0644adac26439ebd66438e6636437af456430b85d63e43a6763d96ca563d1eb70639bf722639a5bfb63965c28
  | 7, 21 => 0x6c4a4ff06c3019736c24c4ee6bdf2d786bc7b2ce6bb879b16bad69396ba0ff156b9d21576b9ca6a46b9b9cb66b8144326b7beadb6b6f4ef26b5c75836b54a6466b504f2a6b3804a96b024b4d6afd64966addaf2e6ac73ba76ac5e7666ac4e77d6aac26a66a697e6b6a55e1356a3a5f1d6a38ec4f6a210a886a1cb47d6a1b4ff26a161b426a0ced6c69de091c69ced13669cae70769be6e3d69bc6b2669bafb0369b7dbab69a04c35699d81266991695b69904ec9698f8f7769858e97697e6e45697c5b60696dcfbc696a7a8269658b746954d601693e13e0691bc381690b0d396904c4436903905d68ff83c268e1164068d753bf68cd9ffa68c40f0e689eda76
  | 7, 22 => 0x70d5ec6770d1106770cb1ea570c70be970a1cd2a7099c0fc70827fab707653cd7029630f700f7e036ff0d9016feefcae6fc727d96fc4dd036fc2e55f6fc2e2136fa45a446f99d1ea6f8f93f16f7c69036f6ddda66f66647d6f658ee36f508a4a6f172c546efc04706ee594e96eddc44e6ecfd4766ec2e4276eac48236e9f61156e991aae6e9613836e904ff06e83e6036e7696f56e6dbd796e69341b6e5a34d56e2a2c416e2912af6e25ed676e0d8dc26e07b1dc6dfb2ed36df9a8166dc5812b6dbdca856db1357f6da035b16d72199c6d6cbf2a6cfdbd106cfba4ef6cfa59176cee3c8b6cd730016cd163926cca8c826cb455396c96dad26c5be4026c55ce41
  | 7, 23 => 0x769d94c2768d3e1e762971fb7612f56075bec12075985b987590c5d1758c81967582c1127547f2db753c1a05753a29607529fb577527fdbd751e1d4c74f8e94174f8aee274ee7fdf74cc570674bcc57d74653a04745d9d987440f117743b6ebe743a72b1742d675f7419a07b7412504373fdb2f273de7fd073b7125c739d6ef273964a8973944620737e297e737229507369c58b735d3d7c732172957311c7297310265e72f8e37072c7a5f272ba3b1172b857c072a8708c72a6dec172a6222272789a29725ce89b7255cf7c722b99a17224cbf971fe46de71ebea7c71b8b9ee71711589715adeae71541dde714ed6f070e8ab9670e551cc70e541f070e0d1a8
  | 7, 24 => 0x7b8055d47b7c8fb07b5eaecb7b2874407b103aa87afcd7057af934217adce7bd7abb7e1e7a9eb29b7a713cd17a6bf5b27a6b9abe7a4f336e7a465f9c7a372d217a32e6c479fd2fbd79fc07f679e0877079b5f001799febcd799b7a14798d994b7981f19c795752d27941415e79125abc78fa5a2578ebe05e78de9bf378d0df7878c7f7e578ba6f2e78b94480789ffcfc789de8b6788c2ff57879d861786dfc597860e639785ddb1278225a4c7806e96477dfd53c77cbd18277c708b577c5665477ae61357794c80f77917805777857d8776cef35776ab1d2771054a9770282c076fe0e0e76f7253976e48b8376e3013076ccbe8c76b7686576acad03769f1642
  | 7, 25 => 0x80c3248980b4f63780b185228098640b8086b7e68084d4d28080ab1d806c43f7806943d180268b7b801aad268019ed81800315897ffd68267fe493a87fb7b7577fb14ce97f56da637f295a5c7f27294d7f21f4997ef7c8007eef988d7ed1dc287ec81a5e7eb5102b7eb3423b7ea67c687ea0a7df7e76f86c7e6b005c7e63efbf7e62c7897e5eb0787e3030dd7e2cecd07e151cff7de5e2f37ddb6c327ddaf2c17daf3cfa7dab38cc7d88ebb87d87996f7d6e9ad67d6b8e997d4a419d7d22d1117d20a7bc7d0c8cbb7cfb3c127ce0aeae7cb55eb97ca79f477c85f1297c7f02d67c3b9ef67c2e85b57c1d2c577bfd110c7be2911e7baf134d7bac4d1a7b9f8065
  | 7, 26 => 0x856ed477856a8c2985575c348548862085475d75851f0fbe851ef2528515b8cd84e0f7e784d9565e84582d55844e15478444c2a684439cc9841cbaf984135e9584013d9683eda90b83caa13d83bf71ac83b377ea83b31a7d83afd670838cae8a8388e1cd8369a809833e3f82833c7e948328c4a2831da5f983079e27830396188302b3d682f7a9aa82f711c782e3654682ce7b9982ca2daa82c9e5be829b46c1828a46f38267f891825c2ade825b03ba823fe56f823c975a821e523581e71ca881e0a19181c8c2f4819c26e6819ab9cc81704eb8816e57908168cc8a8160c73d8158eba38147aab0813129d18128f3f3811a2ab5810ac0a180f9bccb80df1339
  | 7, 27 => 0x8917649e88f9edfc88ef6b0288e7509e88d4431e88bd9cde888486d18869664f8856fc83882cd8b48826a0348820d2418814125c8812e91f88013b6787f2185f87e29fff87e0e1ce87d4677187d4247987cc9a7887ca6cc487b698fb87a82a1f879b61628789fb9f8787c237874f8de9874104398738119c87299de487198e618710d376870de19f86e8582086e3b0dd86c9f92086bb989c86acf24a869e7bad869bf27c86819cfc8669f43a865fd91e86453eb9862ef221861a5c818618a37a861792ec860ff203860fc652860c2be68602dca985eb68b785eb09f385e6419085cf5b4385c3ca7585bb21a985b33c3885a1ba9e857f37778578b22a8577d885
  | 7, 28 => 0x8de46b678dabfb228da5d4788da0b6888d9ebf6c8d915f9c8d7869e68d7641378d76345a8d73f9a28d4af77b8d47ec548d3569708d2c30e48d1c9ae08cd8809b8cc9e67e8ca6ef548c86d0e28c7cbb378c7335da8c6c29718c50b03d8c3a62658bfdff5a8bd22dd88bc200e88bb9cc5e8bb1328c8b975eff8b7f50dd8b792e568b6d2c9d8b6a2f168b67488a8b5806898b55b5f88b44d04c8b414eb68b34a47b8b2959b78b2008838b1addd68b1498e28b0074e58aeaa6c08ab8eb818aae30e98aa2abe88a7a9db88a76d6d98a7535398a5c54a88a441a6a8a0fc32e89dd480289d0fe8389cccd3289c21aea89a4a62e8981268f8944bb888941894689284873
  | 7, 29 => 0x93cfe37993aa486f93aa420e9396c2b6937ec4bf9366975a934ff48a92cac88192ae190992acd3a99296efa99295b592928fe50f92890d2d92352ad9920ab8fe91e1923691dab36f91cac90e91b813ea91b629f491b5b16291a4fefe91869cbe911bcb6190eb9e8f90ccfe8890880b659078869d9061903f905656159032bced902116719007e3a18ff96af68ff6a4168fe7fc698fdac9c18fd509a58facd3798fa710478f946e5c8f912a818f8f0fa98f8cf8c18f8b65ae8f8a7e228f81b9038f6eb9328f69047f8f58e8148f577a9f8f4ddcde8f1cf8068f14083e8f088a868ee740ff8ec451bd8ead3fb68e902fad8e7492bd8e2a00f88e1aba328dff31bb
  | 7, 30 => 0x98e1b65698db402d98c051a598b76a5d98b083f698a41970989031fa98810d0a987e4d799811ba83980f33cf98032c5597e1baec97b23759979e9579979cf6bc977746a6974a5a399747c874973b0d549714711d971329b9970f84cc96ed6b4b96dd1e1796d72ef996d0132196cd8fb596305e109613053595e9151b95cc8b0495cc24b495c7433b95b99e2f95afe3659599280d957fdd3c957a19a99556de689553881e954d6df695302760952b22c5952537b9951f69179518109c94e8795694bc7e7094b701b294b0dbf194afe613949410e39475b1e394759ec394669d529437159c941fa7229413414f940b25729400e2b093da0a2093d933dd93d352ba
  | 7, 31 => 0x9cbeb7b09cb54cea9ca0aa3d9c926e6c9c85c6c99c8572a49c7a4f819c7675b69c6d66999c6cacbb9c5dfccc9c5651499c27b13a9c17c1819c13af269c0945a09c0841379c0635639c029e899bea9eb89bd8f2ff9bd8bd039bd4a9df9ba5a9de9b8c98c79b7ed9389b77c2189b4a7a419b2dce579afbccdc9af3a5179aeb76b19ad915579ad61d679acb50b09ac5bc769aa960819a9e64db9a8bf7aa9a759f419a67f3379a56ee569a4707359a43ff869a399e549a2873fa9a1c8ce899b88cb799b4d66a9991cfe9998bcfd19971633f996bf05399675f0f994a6c089945b1399937be1a991a12f199183873990ffb6b990e95b2990b8d269906cc3b98f5fe4c
  | 7, 32 => 0xa15fa9dea14a8c27a138fd27a13530fba1197445a10bf6fba101dc92a0de5c31a0cf4c71a0cbc47ea0ca5129a0c3716fa0c2a23ca0a58af5a093d74aa0855b69a07a6a93a06bbb55a057b4f4a05159cca03a73baa010042ba00525279fefd2879fbc83de9fb4b22a9f95246c9f7bf9f09f74842d9f67cab99f6457389f56ae149f20049d9f1e0d229f190a979f1871cb9f1792e29f0c24059f06ad0e9efc6afe9ed42a8b9eb2adcc9eacaeb19e7b41be9e6f30de9e59eb029e58602e9e4ff7719e45c9dc9e36b0469e2963479dfb72369ddf60659ddd1db89dd23f489dccd3d09daa7bcd9d9b72049d5377919d1c0c8f9d0f1b609cfcfcb29cf6d7539cee2e9c
  | 7, 33 => 0xa5d302cca5cc6a95a59d7b87a59d5484a59a5c9ea596fabaa5948afea5912c5fa5904268a574db23a572f865a55d8768a54714f0a5447680a54213c6a53f8738a51841d6a4fa98f5a4e72ef8a4de7bb2a4cc9566a4ba1775a4b7b929a496e4bba458ca74a44d673da4414996a427599ba4245d5fa4234630a3e9d068a3de66afa3dc3944a3d083eda3c75777a3c3b2faa3ae62ffa3a3d1d9a39c9fa5a3731f65a33576f6a32d150fa320cff4a304b735a2f38e3ea2c93c18a2ac4ab7a2ab898aa2906beaa2785d63a26ac316a24c4c38a23d3a6aa228926ea22151bea219d787a214873fa1e07972a18ed7a9a18855f8a17dddd8a177ed5aa172db3aa1607947
  | 7, 34 => 0xa9ce7a41a9b0a30ba9a5e236a9907e58a9792550a9781c6aa97724a4a96b3d5ea94faecca944cd73a93978e1a931235fa91edd7ea91b1992a902c6c2a8d53a84a8d0e661a8c30515a8bd2881a894d850a86ea390a85b9c23a8581193a8579795a84a90f6a8442ce6a83a05cca82e2574a8255610a82101fba8126a7ca7eaf4a4a7e03bcaa7d06981a7c8dcf2a7ba6418a7af40b0a79c234da7919135a77d7de0a76cd643a7683111a754e387a74efc98a74520ada73eccc8a713fbb5a70c7473a7070867a6bea662a6ae84b7a699bdbfa697cd48a67b1818a65b951ea640a41ca63833fca6375980a61e2418a612076ea5f87e3ba5f26df7a5ef21d7a5ea9f91
  | 7, 35 => 0xaf365ea7af2498e4af1e262caf0aef8caeffc06caee11953aed207f3aea8cd7cae97b0e4ae7a07f8ae45eeb5ae313aa8addc392fadcd7a96adaa5cebad9e7681ad7a433cad6ce09ead5e09e2ad13ee5aad0b7125ad09eef0ad0806d3acfbcbc5acf9bbbcacf6fa26acf6a118acea1909acbf819aacbd3eedac9f17cbac94aec3ac88a6bbac6240b7ac614bdbac4ef3ffac4bb155ac31d9b6ac203c81ac08d977abd61055abcc8859ab91e6f0ab84c9f8ab7c776eab738d99ab65e7feab377bdcab10a136ab04c9ddaaf7e2b6aae7c260aac96360aaaa4cddaa996aeeaa82d705aa7cb906aa66f2ccaa5027c2aa4ba25eaa452991aa334d52aa0f9412a9faaec3
  | 7, 36 => 0xb3562109b34d471eb34c3be7b34b0235b33dffa7b317d1a7b3173fffb2f698f4b2e7db00b2e7c913b2e61f3db2dfd59fb2bd40dbb2b9f9edb2b438ddb2aa4fc4b29e475cb28f99edb2708ed1b26e7a3fb26acb3eb2634747b247c34fb22e5d43b22ac669b21631a8b1f1e989b1ea3e9eb1d56b86b1a60c98b18896bbb177d426b16030b9b158ad0fb1475694b146c193b132dc5cb121f9ccb11b3480b0f356e2b0e12fb9b0c74a2eb0c4a235b0bd8805b0afa203b08e6291b0799eccb061d35ab0443e12b03b1c5fb03a3025b02b52ffb0154818aff67d74aff5dbc7aff56afdafec201eafd6dd83afa76697afa392a4af850520af78aea8af6bc115af552038
  | 7, 37 => 0xb8d47297b8cf998fb88ec8b7b886036bb8565946b839de42b8261bbdb802dc33b7eb87e9b7dd9f80b7d97460b7d57de9b7d3b0e4b7c28eabb7bed18eb7b6ff89b7aa7e56b7a3cdffb7901f62b77c5827b7401fceb73f38ddb737b8cab73008afb72f4b60b72bfc32b72a0472b6e531a4b6df6e11b6da53a8b6c4937ab6bbff2ab6ad8349b690da00b66db2f5b65b783fb6355c70b6187b80b5f6083db5e59541b5df9bc7b58ff299b58c339ab58c2b88b5737f40b56f6cabb54adce7b53f2d91b533f09fb52bb7ccb5227ed9b4fddd0cb4b7ad7cb4ab2536b4660b32b4603763b451dbfbb41f3c63b3d5df57b3c24a54b3954d11b36c0fb2b35f22cfb35aefa8
  | 7, 38 => 0xbe159bfbbe088b40be04ba19bde508e2bdd8c9eebdc4d661bdbb02bebdb7f6f7bda123c0bd8cffe8bd70375abd5d99cebd53855abd481cb7bd41a8d7bd3b54e6bd2e3e28bd2dda18bd266794bd197d31bce5a140bce2c1bdbccbccecbca51a9ebca06b93bc9c95ffbc8cd216bc57fc22bc4e049dbc47357bbbfcd59abbf2c071bbebc4febbe6e79bbbdea910bbd5d798bbd0734abbc7133abbb9ddd8bb82aa29bb6bf353bb67af18bb49c479bb389c78baeb4c1abab729e8baa4bb1dba506113ba4d6184ba312632b9dd9279b9cdd598b9baf3f4b9b4923ab9b21282b97a58bbb95051cab9357910b9238bb6b911a0c1b906d2ffb8f6e726b8f04debb8db102f
  | 7, 39 => 0xc37b4137c368bb42c364193ac35a978dc35a0575c2f087e7c2e7ba3dc298bdd1c28973bbc273d935c23c5316c23bb69dc2377025c22b236ac228c3d9c2140df0c2084a63c2023a04c1fd94bec1f7f2dcc19d6632c16eae9ec1678ca9c1558437c14e859ac1438dfbc13fe9b1c13dbec6c10c93d2c10adb92c10593c9c0eb8503c0c437dac0ae4188c0a7fd53c07672c3c04efcebc02871dec0218d1ec001b6bcbfe054e1bfd9b46ebfd73578bfb38835bf9a2232bf945e1fbf9201d8bf6ce847bf653cc4bf4a4801bf487896bf2fb475beee72e6bee8615dbecdb28fbeab9042be9f0fa5be7b933dbe622dacbe54e56bbe4929dbbe42d1bbbe390894be36b069
  | 7, 40 => 0xc8314ce3c82649cac81b12f1c7edc099c7db80e1c7c6f986c7c662d3c7b9162ac7b58e37c779ab2fc7781b5fc775e74ec7631cc5c75c52b8c75aa013c758fffbc754dc80c746e14dc740ca57c72eeda1c72a8082c722d832c6fa342cc6d9a3e1c69e7be3c68acfd0c686c8f2c677c7a3c66f5291c661e568c661a8abc654fc98c6357f08c5d82793c5ca4838c5c197f6c5c0a9d5c5b84604c5945edcc57d4818c572457ac56636b9c563420fc53b428bc52e1fb3c51c6308c4ebc643c4e571b1c4d63160c4cca2acc4c8bfc2c4bc0901c4b98e87c49270edc4755f1fc4628c2dc44c184fc43f317ac43bc065c42a97ccc421d5b9c4085248c406c3f6c3f04a81
  | 7, 41 => 0xcc78d20ecc6e980bcc6a1926cc5e9a47cc4309eccc414862cc3dbb03cc35fd22cc284a3acc247446cc224b71cc198cebcc0378cbcbeb7834cbd552eecbc9bfe8cb97948bcb7d8f0bcb7d4e04cb7c3922cb5c187fcb53dfaccafc3a61cafa3d40caf409afcaea07e8cad0f34bcabe2c2bcab12130caac0d7dcaa3de62ca8e7a80ca809efaca7f4c12ca7a03dbca7074eeca62ee03ca5bcfe1ca5a887dca4e82bbca288e20ca286de4ca2828fbca1ff028c9ea6d51c9e39e8ac9d473bdc9d34933c9afe55ec9901028c98e47ffc98b03f2c95cf1a8c9363eb9c93615f1c92b194cc9240959c92149e9c8e2cba9c8da031cc8bad4eec88b6f27c85561cec8375860
  | 7, 42 => 0xd1f976edd1d6f8bfd1d61c66d1cd8381d1c7e360d1a0f434d187ef47d17fd6a4d16ca0bed130e37ad1214eecd11415f4d113e0a9d10ff778d0c81c38d0b349a4d0b2fbe9d07fa50ed0412371d033d5bbd02922dad008a737d00843b7cfd785f5cfd24ec8cf73c5f6cf43767acf41e8d0cf2e0516cf2707bccf249d9acf1271e4cee27a34cedaf033ce997a87ce846d20ce328fcdcdfbffc3cdfbd8c4cdefb0f9cda89e8dcd8357a1cd66305ecd65b544cd4803e3cd4016e2cd3bad64cd3ae17acd38e321cd371d9bcd34ca7ccd197cd1cd18a10acd168054ccf8af74ccef4fa8ccde85f8ccd70c5dccc385a2ccbede5fccb4cdb1cca526a2cc98182ccc86101f
  | 7, 43 => 0xd5d51448d5cb69d2d5b41e40d5aa7164d5a576d8d59852cad5920e95d55ef992d55aa58fd5443201d53a0bc7d532849fd51b0240d4f48f2ad4f2c122d4f26931d4eb7512d4deb343d4d3b822d4b0fdb3d4af0c43d47b92b8d4596a20d4520b2ed43a869fd41e742ed3ff0dd7d3f580b8d3d3e2c2d3c5c492d3bc9f88d3b5450fd39ec4c8d39501efd388e184d3818b95d37f1829d379eceed338bdb8d32319d6d3172ba3d2f3f4ccd2f274dfd2e797ebd2e2b363d2e08393d2db6bbed2d17233d2b65212d2a51400d2a20839d28da698d2824f4dd281ea23d277150ad2754b53d257e8b9d248b3d6d23c8d64d2310868d21a4e1cd2103e12d206d0f0d2038e73
  | 7, 44 => 0xdc05d2a1dc045d3fdbff3966dbe1a6e5dba270bddb61d8e5db61cf48db27b5cbdb24685edb1f904adae88803dad4760ddaaba938da8c7f71da7ab10fda67595ada5c56bcda551605da2eb777d9fde2d5d9ae803cd982c8fbd97cde91d959f241d92ea3f0d8e66b2ed8d386a4d8c69522d8a57436d892d8add871de4cd86150a3d851463bd841a5abd825bc9ed824896ad823951fd80f2da2d801ed6ad7fdd228d7f10eb8d7c8ad1bd7c51096d7bcbfb8d7b7ad4dd7a58e9fd79d9abed793416cd78d448dd7899138d7809995d7802c80d76bb5dbd74112a8d734ab98d70123abd6d98d7ed6a4388cd67efbc7d647910fd63d5bf9d6087cc1d5fede1cd5e8c7b9
  | 7, 45 => 0xe0a773f2e09a2384e07f22d5e0783363e04d6edde038781ae010dfbae00dbdb6dffb111edfd4192adfc00a73dfb96348dfa83d6ddf99d6a4df961ebfdf8148cadf73846edf66fd53df4022ffdf313bd3df26c378df1cb809df138139defb491adef54073deeb28eddee4c313ded551a2ded47e93deca2a17dec9210cdeb1fadbde9c937dde91cd35de6e0245de50ece8de49630fde4702eade3eec65de2f0011de0bfbe5ddea6151ddd031a2dd61b642dd52a862dd31dd94dd2b9c24dd2587bbdd22f5f6dd09945fdceb956adcda7a6fdcd7dd1cdcd08353dcc898cddc990143dc8e32f7dc851221dc7ccd3adc7a461adc28f74adc15be7adc0b8b92dc06e26a
  | 7, 46 => 0xe6936f92e6895e78e669c3c7e652343de64e9498e6371234e6343ff9e626c786e5ffadd5e5c458a1e58ce943e58863b2e5728106e5465ba0e543ac24e542f83be531cb14e52648e8e521b1c7e50d18f3e4f254f9e4b758eae4aea01ae4a9c7bfe4966ad9e47b2b3be44a5e60e414a759e40862a6e3cc8b76e3c50175e393c85fe38d55f2e3866ba8e37f5dabe311d1c1e2f73a11e2edef62e2d1c9bae2af43c4e2a3a791e28a04cae283c095e278fb6ee2785dd5e27552aee26d9beee26b31cce2590ed6e249a68be222f463e2096b8be2085900e1f74cd8e1e47322e1acba96e1a24e89e1909ee4e172e9bce160c0a0e14d27b3e1469ddee0fc3670e0c6e272
  | 7, 47 => 0xebfd3c28ebe7f7e6ebdaeb21ebcc5e3cebc56ff2eba1714ceb9c5f34eb938e81eb92801feb8cd559eb815009eb72283ceb6c59e1eb5bbcf8eb406b8feb38b4eaeb3248b5eae36aa4eadc660dea8f881aea8b3a97ea8706daea61766bea4e9f6fea38e683ea26b1ebea080100e9d791d3e9c5a95ae9a376e3e9991d85e9942c9ce984f115e9662a53e9430aa7e92497e1e92139dee91e322fe910a478e8ff242ae8b32ee1e89fb0f7e89f5651e894ba39e86884c7e8538ae5e8336057e81fda29e811424ae80761dfe7e0db0ce7a19b88e777b7dae7590b5ae74e08bce73ba6c9e73905e6e7381f58e7253829e71f4036e6f44342e6eba6c8e6e489dbe69551c9
  | 7, 48 => 0xf0d81ed1f0d31038f0be3d76f0b437f1f0945cbff0857a5ff07d827df07d3df4f07b02c5f0799319f05e0487f04f83c2f047ce9cf0296f4df018f72bf01156c3efebc632efbefaafefae6c75ef95be8def7ab892ef5fc13aef57b8faef3f8a25ef335fc1ef14a663ef13d2e3ef015542eefa0b00ee985603ee8ee4d3ee796e1bee769129ee68e027ee459ecdee36c9a5ee343295ee2a154aee22b118ee091011edc06394edbb694cedafec3bedaac90eed8d83bded6973f8ed5cd378ed5ab316ed59ca43ed496387ed41d782ed36436aed2a2a1aed0f2146ece2a26cecc5cb2aec9ca3e1ec87d0bfec72facaec61ae47ec41d777ec32fe97ec2f0875ec28e3f4
  | 7, 49 => 0xf5c1fe84f5b82fb1f5b4f1e4f5b0f3b4f57ec026f563e839f54a0a26f542c7dcf53ba919f52f2ce4f5118c29f4f33b7af4ee35ecf4e61d0ef4cbc5a2f4c930adf4bc46d5f4b9f515f4b303e2f4ad3575f49876baf49777c3f46969daf42dbcb6f423b802f4211c37f4081177f3ee0630f3c78861f3acd201f3a8a818f3a1c7bcf391ebd2f3733036f37209e4f353e2dff3487b4df3337451f331bc3ff2f994b6f2a68acdf280ddebf27b317ef276d24ef25261f5f20d0738f1f72eeef1e406f9f1e257c1f1de31ecf1ce1097f1bbfcddf1b2d8fef1a7b5dbf198f40df18b6326f1784439f16df488f1411580f11de759f1195156f1167821f0f73096f0eeb9e8
  | 7, 50 => 0xfb56d375fb2d2338fb26bad0fb185e60fb152cbbfb10d8c8fae284f3facfb439fac3d065fabe92b9fab042fefaa6bb02faa05ebffa4e962dfa401aa7fa2d097df9f2d9eef9d2155ff9c44b15f98630cef93a5051f932c89df91c22e6f9158fc7f9091736f8f9f19af8eb63a8f8dbc959f8dbbda0f87e8759f871b900f86ed2d7f84eb846f848f742f832bf9df82e5cddf8272205f8037aa5f7fa1a29f7f54a0af7d8efe4f7c43d1bf7b5ac65f7a500cdf7813a1af7717167f7712f20f75ed51bf721c153f6ce8464f6c05a35f6b5bc52f697dcf6f696cbd8f68e4a3df67ab570f644ed0ff644b462f635e596f61649e1f60e6587f5e6a71cf5e05daef5c74da0
  | 7, 51 => 0xff478495fee73185fede0965fedb56c1fecd8eb0fecb4c03febb539efeb63db1fe83e1a5fe82066dfe7e7e7afe7dc54dfe770e46fe7023cafe6faf54fe69f639fe64aba8fe554becfe2ae4a5fdf6a660fdf3875ffdeaed64fde5d6e4fdaefc54fda25f83fd99ff10fd8e4bb2fd73f514fd676c26fd5810dbfd44f826fd43650bfd414fbefd3dc0c9fd1eab16fd1c6b22fd196846fd05efccfcc6eb4efcbec070fcb47adbfcb34f47fcb0afc1fc8bca0cfc697111fc615586fc327fb3fc30d494fc20dd5afbf38323fbe9fb27fbe87b9efbce9b1dfbcb785cfbc7748afbc60337fbc44bb2fb99b443fb88fb78fb84f944fb7e7c6afb71c623fb6f852efb6b201b
  | 7, 52 => 0xffff0634fffea3a6fffc2c75ffe23765ffcf6f8fff9ff7b5ff945926ff86098aff6c8312ff4da10a
  | 8, 0 => 0x111d5c611106cdc71101c9f510dfc44d10bcd6ce10af5719109989db0ff454690f970d4b0f8db40e0f52f7e70f1faec60f1c517e0ed133ec0eb2ba8a0e532e160e50224f0de1f81f0db6ae630db3a33c0d2e3d660d2c2e290cf6d6570cda57470cd29d6b0c9500f20c5bdf350bedd9ed0b8bbf6b0b15b6280a9f6c030a5133e10a4a180909efeca5092808eb0907828d08cb2a3508719fb807a389060790ca2a07852a5a076d9aca0769545207540f080626d89105c078cc0544cdf604e56c6204338c780426a54103e572760327c5450306fda902fbbdeb02f5fddb02e9db2402c7e1c60296fcee020fff7e019bcd0d0185e19d01737d8800f26ece001d03d1
  | 8, 1 => 0x1eb180c41eaec2be1dbf2e791dad523a1da3c2791da0f8bb1d42c60e1d22f2e51cf1298c1ce606691cc9b3b41cc1ea541c8d2d2f1c1a73291b9b06e31b54b30e1b36540e1af782c81ad3e37a1a6beff41a51558f1a28899f19b15e681983ef5b19728323196926bf194d07b41917953718ed5c0818bc18ae18b98c20189246be1867ad1418097fbf18035660179ba5681773f9151742223f174164871703b38d16ff67ae16ed244d16c885cc169f5cd9169ad4dc167ebc1d159b56a6155b070714f312d4147be17a14755aa714445611141f8fdd140ddc3213cb5eb413b478a212c7ac7e12b5374512a036a6128177ed12766fe6126ac74e11f546a611c9fc59
  | 8, 2 => 0x31c32ec331b30d7c315f0dca313507a63116eaad30cd8a4230c2219f30797d6f30452eee300d39e92f1583e82ee5f83b2ee1b4002dbb214e2d6782ad2cf45da32c9d909e2b5379482aa950482aa4095a2a9cb8fe2a3604122a339e2929e93d17293de18528a5bcb427d93e0027a4a97827928aca26dddbc726c74c06268e2ccc25e00859259565192547379b25029ba3250036df24f1d90e24c4815c24923197248349f2244d7067241a19e7240356ad23fc0e4423d4986c2370825c22f2b39022b3913a2222d2642209c14921f40ce021b4474221a9023c214b27412136416c2085ba6f2075d0ad204508b5200eb3ab1fbe639e1f96edc61f505e561f28e87e
  | 8, 3 => 0x43cb0728434d74414307780a42ed440f424b4c73417604ab414c6349411da5b740fd5c8940f62fdf40b9cff8409e34a4408d4406403d8a8a4038e347401f2b8a400015073fd89f2f3fd242ec3fc0243e3f9ad3953f643da43f521ef63ecde4943eb72f933e7442283e0da1cd3dad5fbf3d9cd9ed3d99f5103d4e78a53d084ce73d0508da3ce83b323c8ae61d3c5cd0913bb15d483b9517d93b76d13c3aefec363a9cdd1a3a1aa6c239dbea5039c95bf039559c2f392a121937a8b67b37a1d1e4376a4f6936de1e223661bf2536209e1535db239335a8333934d1c21a34bd92e334bca48e33e83ed833c0c900339b92063354954532db8bcc32c96d1e327c9e7a
  | 8, 4 => 0x55daf933556cf3eb555e780a552f3dc75516b86d5514da2a5400b90d53e9ff7853d94335538ed0be532b31af530dbf2152e1023b52d41b9452c6dafb526f455b52652dd551f0701b51bbbb755164663950ba5f8b509f8ca3509cfade50429db54fed6a864fc5f4ae4f85907a4f1c75a54f01e97c4ef5be6c4ed13bb34dcff4e94d476b1d4d2f3c8a4d2e4be94d2885244cd3f7294c034b734b43cfa04b36c4a04b0d46544afa31684ae5bac34a93910d4a258bc548e4421348be36e948a30f4847e5621747aec13b46f3f1d646cd9c50469d1ebe465f78f8461f18e845d1eda1455fb1d04541e84844aae862449d41de440fed9243fdcee443ee7c4343cfd022
  | 8, 5 => 0x664b1a3365870c20655e0be1655be55d6521bac364ede01564bb1a68644d15206438425e63ff7f4763e020e463d8096f63716914630363cc628eab4b62740fe8621b7fc562125aeb620d6f8d61fe340661b0ce8d619f6a456167758561356e34611f665760f5b64260a42f0260965ffb604bbc7e603fd01260364b426001d5a75ff63ef25fecffb25f6ce3e65eec2d245ee65ec95eb2b9d25e6214035dfdbd4f5c8aa9605c6c86d75bf8a09c5bcd8fcd5b919bb95b8a9b545b7badac5ad310425ac80da45ab5abb15a4482815a18a3d959428c4e58bcfd2358652e3d57c46348572b3dcc567ab1f456713ef9564fc878562852a0560409b255fdc57d55e7a0d6
  | 8, 6 => 0x751d0c7d74e1c74f749f06a7749a204b745985b3742c1b037414985b740279ad73f742fa739f2b397391a151733d135672f58c2c7278be2072675a3b7230429971e3fb2171801e44711403f870e422b07082196870227bd6700149d46fef2b266f9675c96f321f156ee525036ebd78496ea16f056da70e656d97aec66d42739e6cd46e566cb455396c8cdfa26bf5ec266b58cb236b3d020a6afb3f026af4746f6aeac5db6a866f276a48894c6a314b076a20792e6a04d46d6999900369904ec969415288690b818468f8c50e68c0f37f688b9111686021f6685bd80f684ad96a68364bbd68273a5d67e36ec267af13ba67a3692b679b211f67360e8c6722ad00
  | 8, 7 => 0x877f470c86bb277686448212861b4d85860a001b85db428985b3ccb1859d96c6856ebf55855c728484d2c17584d0ab2d842625b584135e958402ce3784013fe783cf364583b8206d836a9b7e82fc963681f4635f81d2870381a2fbbd816c4ed88130b34b8124f5e7811ec7de81127705810644fc80b18522805efbd8804dee4d801c3ae37f82a65d7f2d59fd7f1e4fa97ed5e67c7e2b63ca7d57e2b57c3a52057c1b05047b9abeb87b84bff87b4367897ae964887ac3e1087a98c0657a5ac6337985c09778e9908978d7caf178c21ab178ba6f2e78a93579773a3b4c76e1ad9c76b73a477673e45e7663a7c676518918761caa9c75a337077547f2db752fd481
  | 8, 8 => 0x9a02cdee99d4553f999e3acc991cda3d98fd6fd798eb512998c8770b989ed4679839f57d97de4ccf97b7adba97b3be8397a2ad88979476b897941ecf96608734964fc4fc95f9626495cb9afe959b5dd2958aec45956af0e4955b050b95546bd094dbd1b494213f909406f9df93a06ffc9353153f93494f8992e1305c92bd4609928a0576913e368f90dec3a290c0e845903af60b8f95124e8f87e3d58f0950aa8ea1b5b78e3118c78dbf9f568d8425078d4f66ca8cb80d3c8c90870c8c6c5e0d8c5ba5cf8c53b6888c27a7848c0b847c8b9a7c8c8b3625d88b1d15ca8ac1d3288a1d4ea2895dd9a18911bc2488c8f86088c3fb8588a3b6dc87abe57287a84624
  | 8, 9 => 0xaba7945fab858806ab75d046ab2b8525aa7319c3aa70fe3daa6baa8ba9d2705ea99d0106a96bd003a9536d8da92e1f67a906a98fa8fdcabba8dc75baa8aceb64a888922ba7cbc393a7697e48a7420870a6ea9da8a6bea662a69e95f1a643b4c5a61c3eeda5dd0329a54e664ba4c9dd97a4c92733a3dc3944a3d3d878a3ac4ce7a38fee89a38e18eda2729855a1f4e361a1ea2ffda1a94993a185d949a184c90da08ce91fa07a6a93a039bc459f9b20929f574e1a9f36c9de9e9b8e0a9e34edaf9deb9d439ddb52d89dc6e8679d717a869d3b975e9ce2885c9c26fc249bed4a379bca85189b87d20b9b4c7f429b237b579b0132a19a8d182a9a80d3c49a1c14dc
  | 8, 10 => 0xbf942fc8bf75efa6bed51344be871248be2c3e52bdf9dc12bd541193bd4e9e51bcc844cbbc9c95ffbc41653bbbe6ae2bbbaec883bb67486ebb5f66ffbb32f41dbb06d224bab4727abaa031c9ba84354eba53eca2ba322c81b9fc0058b96ac126b940c30cb93140c9b8db3bf4b806c79fb7d2f7b7b7acf0edb7aa7e56b6c9277eb6c414e4b65b2236b5f481dbb5e0fc76b5611d4db523cd87b51da5ecb413c523b3fbed6cb3ef6d88b3c7f7b0b399a266b3954d11b32747c9b24f2404b19e29acb1838f47b158ad0fb14a7c74b1295a81afe37ca7af99e6ccaf359018af1d0a4eaf0a244eaf06261eae9fb3e9ae6ff2a8ae08364cada97aa9ad48081dacab5189
  | 8, 11 => 0xd64ef1c4d58f793dd544585fd519e096d5053b33d4c65289d4034cd6d3f12e28d3ba0645d35f5289d358ca24d277431ed24ac501d20f18d0d175aa0ed111535ad0bc3a17d0ab1f49cff609b7cee4c42bce16f6e3ce0e84ffcdef810bcdc54d36cd79adfbcd52d7cdcccd458fcca5cfb7cb884e68cb78c448cb694c08cb41d630caf302b8cacb121cca94fea2ca5896e9c92fe007c8f91191c8bac5fac88323f1c8357a45c7abb727c76b3ee8c74aa3c2c6dc9e7ac66da089c66c1ee5c6457565c629c73fc5ca4838c58557c3c5825014c5742e9cc483f80ec41fa15ac3e57ed0c2d474bfc242cba7c2157f87c18ac36bc11b76cfc08ae272c026c9e4bfa320fe
  | 8, 12 => 0xe7311744e7125d9fe6f82e66e6c3db03e6a45857e6918e0be62388c3e5685c65e4ee680be44ff14fe445238de3a3bb46e3412cc1e286305de27df1c3e23ce90fe2182b15e1f09bdde173acfee0b0bd65e07b3ab3e042b81ddffd34dddf5c7d15df4ab4fcdf1b03fddeae0fc1de7c5035de262b8ede139a83dde38353ddb2f137ddae2572dd8613dddd44ebefdcf66048dccedae9dc95c869dc851221dc604a5adc5b1b28dbff73e2db747efcdb27b5cbdb152e11dae5b725dab6ff36da8a437ada70651bda49f4c9da1f7dc7da1ba67fda067d68da025fd3d9e2caf7d99ad6ebd916e5cfd8fc9c9fd8286997d7c1c93cd7b2eb4bd749a837d71460e3d70ad8e7
  | 8, 13 => 0xf9dd0963f98cef47f8efc2edf7a272fef779aaaaf6b22f67f6b00b97f542c7dcf4ed8e48f4da989ff4c886ecf4643038f42e45c1f3c7c4c5f303e5cdf2dc4118f29f8f19f29bf981f2894adcf1de1c4af1dccc71f1af9c79f179c596f13196a3f05ab396f029aa86efb5a3deef2e9b0feee28738eecba126ee9a4055ee18b783edacebaceda087bded71f1d3ed5a8c58ed070007ed03ec8becf3ebfdece124ddeccf062fec85e6b5ec58a0dbec4ae460ebe13684eb8687baeb7d2b56eb6b0ca8eb500845eb1c83beeb0b7cedeacf38b1eaa4dc92ea5d0618ea36d74aea26b1ebea0c031de9877a69e8a9e5dbe8a202a5e836ca65e7d7a280e7baf5ffe78c552b
  | 8, 14 => 0xff89d50dff652815ff33d146ff257e59ff123350fee14d72febb539efe96364ffe87aae0fe64aba8fe09dc14fdf4a2a0fddc089cfc4e4806fc453af5fbcfa734fba0a51cfb8cf931fb3c38d9fb25dc2ffb1f7172fab21684faa3a2ccfa359d84
  | 9, 0 => 0xfe971ab2f9554771f92dd199ee12c54deab44034e5f2c308c708d5a6c0a94172bc1d1430ba47a138b749d50ab40748eea0e1879590600b5169904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c930358f846f2f71dd0619570811043aed2d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xec9080b10a80600154d5028c00004c82c82981f60c9058c8403ec9880b18a8060000000000013b26402c64a00000553200a300ec21a0b2188000000015038810000000003080f650805909400001208a0046000000000028404002a920051807648005881403001b22a814600001548c028c00002a80405180000550480a3000001c0b20a6060000105038808000000000003764c8058c9403000002a8244080005490048c03b26002c60a01855053100e403ec8aa400148000006416414c0a108c0aa05200000000440e201
  | 1 => 0xa421a4000046454038c0c000d22a62181801803240a30300190a21926060041544324c0c0000000000038000023100200003288281460600650c9018c0c00c228264981800150180e3030002a2a01c6060000000310407b28002c80a00000000000e101001080b20a60600000000000080000000000028014805905303eca180b21a8000000816414c0c002002c82981800c405905303000000000000200654c8028c00004c02c82981800550380a300000140b20a607d930016305000002aa0005180000c005905303
  | 2 => 0xb20a4040062141414c0c008a99242181801803540a303003006481c6060046414038c0000000000000180000234c82000018a649886060063505028c0c000000005082000d92148430300300868246000036485038c0c00c2192051818001540012300000aa2a01c606000000003841000c421a80180001052100a30300000480144000063501038c00000c9a809180001190500a303000002a8144000041455028c0c008280c071818000005905203002322001c6060052540434c000000000050810000000000000
  | 3 => 0x6401440000464c4038c0c00c421a071800000000108104003006281c6060006416404c0000c4a0a07181801051540e303003108281c6060000094434800004a92807181801193500a300001028690060000001050288080086a000718000000434c820000298a420a6060000105324808002c82805181800150281230000082200146060052548414c0c00c4a1a861800000000109105001920301c6060000000038408000a9880718180188414c030300310828046060032505028c0c002088007181800c00280e303
  | 4 => 0x29aa620a6060060505038c0c0000028051018010535002303000040501c6060006416434c0000c420a62181800060280e303003008a81c6000005414038c0c008c9920118000119058c93030021a8601460000650c1008c0c00641a801181801053000e303002000502460000650c9008c0c000a928071818001a45484303001b00101c60600304c0028c0c006202c62981800c8058c93000020a6a00c6060042016424c00000000009082000c8500c93030020a4201c606000014c414808008280405181800192500e303
  | 5 => 0x20a200146060006416304c0c000000005084001094200e30000000090144000021484038c0c000aa1a091800000a03812300001928299060600610c9038c0c008298805181801192100e3030029aa62126000006454038c0c000a99007181801953000e3030000048118400000540a038c0c006498007181800003500220400328848046000000090008800000aa0a07181800d80080630300310828806060063515210c0c006c828051818010d00812300003108a9826000026414038c0000c420a03181800153000e303
  | 6 => 0x3128280c60600650c5008c0c0064990031818019541481303001800301c606004350c400c00008c9080518180000251012000032a0101c6060000100028800008aa280718000019058c53030020a0501c6060006416324c0c004c9a801181800c8058c930300328868146000065101008c00008682c86180000c1324c030300000460044000030006028c0c006481407181800d54148130300192640046060020480038c0c002c82c64981801804340a3000030a6480c606000008c028800004202c42981800003540a200
  | 7 => 0x21a8a004600006214d414c0c000029a8290100000028122000021a010146000020480048c00008ca8864981800d80080a30300200070246000036485300c0c008299220181801814350c3000000403014606000000e0288000086a8084980000c53100a3030031a828806060025494048c00006002c60981800020180e30300000a420a4040041540324c0c00c018a0518180105324c430300000849204000063505310c0c006482c82981801804340e30000218a421a6000050540434c000000190091000014d05905303
  | 8 => 0x32a800246000062505028c0c008292803181800c1434c0300001b00a81c6060032548414c0c008280c051818014d52105303000aa8281c60600600d5214c0c008299201181800c90180a3030031a828046060036481038c0c008298807181801014000e300000006a014400006050d008c0000c498a051818018d40500300003128298060600324c8300c0c008c8a805181800c9434c8300002326a02460000354d4028c0c002aa0a05181800c9058c8303001926000c6060052140434c0000ca20a6498180145510c9303
  | 9 => 0x218a021a6000036481018c0c008c8800518180105324843030030084824600006014d414c0c00c6a0a4218180189314c43030020a0101c606000080a048c0000c4a9882981801053000a3030002a0a0146060020016204c0c002099220181800c93000a30300282a420a6060006948414c0c008680407180001814140a3030002a840246000015454028c0c0080014071800010d0590030000308649806060036481200c0c006ca28011800001a3000a3030020a2001c606006210d008c00000aa1809180001193100a303
  | 10 => 0x282a219260600464c9048c000000190071000010d4300230000182600246000062505310c0c00c099260181800000280e2000030a6499060600000020288000040900071800014905905303003006480c60600464d5400c00006ca280518000019250123000029aa0212600000009430480000caa0a64181800153240e3030028aa01926060000081230800000021a84100000c932012300001320b21a6000005414048c00008622801180000002500e2000002a6a0246000032402038c0c008c004091800001a5210d300
  | 11 => 0xb20b21a6000006940434c00004299242181800d92500e3030031282804606000540e048c00000020248100001000590130000288a0192606000001643480000649a801181800c9008063030012a4a01c6000065505304c0c002c82807180000c9500c53030000046210400000080e048c0000c029286980000d92140230300312608146060046002028c00006ca90829818000024012200002820b20a6060065402048c00000c82c84980000d94500e3000031282880606000000000002000001280910000119324c8300
  | 12 => 0x482004000043500048c00008a99262181801495210d30000000460244000050540324c0c000a82807180000c0058c1300001928281c60600464c9400c0000c6a0a0718180000058c8200000000b1924060062505210c0c008c98209180000c90080a303002300101c600006210d048c0000c021207180000c9058c03030021a050246000046015048c00000101407180000002450820000308648046060065505038c0c0084a1a84180000c82500e303003128681460000204c9200c0c00c21aa40981801885050d300
  | 13 => 0x30286a006000065505324c0c00c6a128418000180514c93030021a800146000005494048c000082992031818011532440303001326a0146060043016434c0000c6a0a03181800d54148530300232608146000062515310c0c0000000070840010d53109300003026480460600624c1300c0c006c92a60181800004500a200003008a992600006510d008c000000120071000010143500300000348001c600004340e048c0000c6a120718000181324c830300232609806000006944324c0c000012064100000000588c200
  | 14 => 0x6080c4060000000300410000020a421018000042508200000002a814406000014031480c0000004051018000035002203000008280c406000010d430800000000407101800001000e20300000a0212400000008521080c000000409100000000540e2030000080024400000010532080c000021805100000003000a203000000a814406000000a03880c00000040310180000058c5203000006480c40600414c9300c0c00a4a8062981801415210d3000031a829806060006940324c0c006a9a8091800010d0280e300
  | 15 => 0x20a204000008130080c000029082901800000381220000000829884060000000304410000019207101800000500e203000006a81440600000c104880000002928290180000304c8203000006a02440000000c932080c00000822010180000354852030000062980406000010500880c000018207101800003000e20300000a021a400000010530080c00000000308100000454c4203000002a014406000009530080c0000128031018000045002200000006098040600000c932080000002806490180000304c0200
  | 16 => 0x829924060000016400800000021a011000000040500200000004a004406000008502880c000000c0710180000414c1203000006a8804060000101028800000029882901800003140e20300000409004060000149430800000010a071018000042412200000000b10240600000d402880c000022860900000004140e203000004280440600000d5400800000029a8290180000314c4203000000a8244000000100038800000019201101800000080e200000008298a406000014141480c0000228071000000035002200
  | 17 => 0x6081440000000d520480c00001900710180000524c5203000004001c406000000602880c0000102401000000025412200000004a81c400000001643080000001020510180000450c92000000064982406000000020040000001926010180000325002000000082880406000009403880c000000064080000001500e20300000a418240600000c800880c000010a0310180000058c02030000082814406000009510080c000022a4210180000434c92000000086024400000005503880c000028a641018000053109200
  | 18 => 0x40804406000010520480c00001880710180000058c1203000002081c406000008403880c000021a05100000003240a203000006481c400000009531080c000022a609000000025441203000000b10a406000004002880c00001820510180000300122000000060804406000011510080c000010a60101800002040e203000006400c40600000d401880c000021a601000000043100200000004a81c406000000002840000000000108200000300062030000040014406000010900880000002826410180000510c9203
  | 19 => 0x6081c40000000c9048800000002807100000004040e200000006a1024060000080038800000029a8090000000454c9200000006418040600000c501880c000022a07100000004240a200000008401c40000000c500880c0000180071000000020412200000008690040000000c140080000001924090180000058c8203000006a10a40600000d521080c00002906290180000001081000000080824400000008402880c000002a071000000043481200000008601c40000000c1008800000018805101800001040a203
  | 20 => 0x6498840600000c910480c0000000460800000032480203000004081c40000000d54208000000218011000000032402200000006490a406000011530080000001000910000000354802030000086a00400000010804880000001920510000000414852030000086a1240000000c502880c00001aa09100000004240e20000000a4a1a400000010d03880000000004808000000434122000000084a0040000000d510480c00002826490180000058c1200000004080c406000010100880000001aa40900000003200a203
  | 21 => 0x4206000000020040c0000000070800000000006103000000002420000000004344000000000408818000000101100000000001c206000000002840c0000202861000000000109100000000b192400000010d30480000002926090180000059092000000086a024000000141430800000000064880000003248420300000a0a1a40000000c931480c000022a4010000000514c9203000008a902400000014d42480000001aa401000000005012200000008a99040000000c910080c000002c809000000053101200
  | 22 => 0x10c1000000000192206000000030440c00000002008180000000841030000000188206000000010440c0000000600818000000100100000000020a206000000031440c0000000640818000000081100000000018220000000003004000000000428818000000002100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x30080000400
  | 5, 0 => 0x680200015058050641805c09000160541404c02048110400f0380d0300b02809020070180001404
  | 5, 1 => 0x2709c1e00807020070980206c100942408c02058040380008821080070201f0781d0301c05c1b
  | 5, 2 => 0xac000141e0b81501c2d03c1d0382c0ac020342a000000701601429048280900c058150581a08412
  | 5, 3 => 0x81f070000001006c150c4020001f0c002048040000f0480e0280d0101c09009010120bc2100008
  | 5, 4 => 0xc82e
  | 6, 0 => 0x1244811c16118451044410c1510841100340fc3e0f42f0f0290ec2f0e8390e02d0dc090d8350d033
  | 6, 1 => 0xb85f1785d1705b0c827168291645815c561545414c41148511404f1384e09c4d1104c0d04b0484a
  | 6, 2 => 0xb8721541a0f8711c05e09c6f1386e0b46d0546c1ac6a080690746819c66194640c863188610b860
  | 6, 3 => 0x194511fc4e1f8121f4401f07b1e8661e44e1e0090542f0005509c091dc12048301d8751d04504873
  | 6, 4 => 0x2342e1988c0b08b0244c228402248821c090480905846024862148420c8209c2002881024800a832
  | 6, 5 => 0x198a2048a12809f2789d1389c0c09b268802644e2609725895250932482e08c91198901048f23827
  | 6, 6 => 0x54162c0af08cae1c84e154a92b4ac2ac1d104410485f09c932a8a91a0a829ca62941a23ca428c78
  | 6, 7 => 0x9cbe048bd024bc2ecba2e45b0dc1a0686f29cb80f4b7154272d8b5100ae240b42ccb20541a154b1
  | 6, 8 => 0x24cb328c93043221443154c831cc6224c5310b8120361041530c320f8660ccc20c01d30441300bf
  | 6, 9 => 0x16c6d13812364d811cd70686435863104d5350d3348d1340cf1709a09c60048ce3342e024cc02427
  | 6, 10 => 0x2507b39827054e50c81209ce438c9b0e42d388e1380df104453781505447374dc284db24cda0542f
  | 6, 11 => 0x681a3c8ed22cf109cf01bc443bcee17ced270093b0eb260843a832204c23a4e8048400c06a39c41
  | 6, 12 => 0x9cfd31485024163f0fb09c3b260ae154413e8f93e0963dc473d8360c844244f5048f409c8d3ccf3
  | 6, 13 => 0x4180b048320d02c200a9024400b4b74147e100924105e2e87840d024044040012238ff334fe27c2a
  | 6, 14 => 0x4390d0b501430b71250b240b23ad0a198281f1091910809c27369070d047110270b8152806811415
  | 6, 15 => 0xa0c7454c6138854501d1202e41409029130486b120f917c324483c0a43b0c91109c16440e438d0f
  | 6, 16 => 0xc0611a0292251118036024120551b468cb0dd190540902c0b2f9182144f1a11736d161b0d01a812
  | 6, 17 => 0x1312309d221c8eb1652130830118152ecd74811f10427054e9058d41051e4742734c660c8c047012
  | 6, 18 => 0x200de0a92a3589818c6836c2e16c9b199294a032104123e127498410b8d2164ac02925490270681a
  | 6, 19 => 0x54274c52309d30048123b52f074940582c0541511c434b929228274752d09ca84452c198551a92b
  | 6, 20 => 0x4d42c2eceb09c871f82e2b9054242e14427025340a80a34c091642e304852b809139334c8340e439
  | 6, 21 => 0x4d93f4f93d4f01a0587c230b14ec922653a405390f8122c0274e009300b9199204dc414d8093c827
  | 6, 22 => 0x2385551c1538c151012411c47518a94146c40432515440481250c61059425046009c151954029c09
  | 6, 23 => 0x1184f2580952c550682e4b8323f94a1b11b054770dd19524005202e068b732815240124dc2e1a812
  | 6, 24 => 0x74a80c05154ca93cc121851b548eb199515402e1012f024272d94f0bc370542d53827534303a54c
  | 6, 25 => 0x1380709c16000af4fcae4255956099349570006355955100d35507b02c9d138b40b0440c01226cf8
  | 6, 26 => 0x580dd29c0917d5f114335788b09c434b8094815d47427308ec054ae570c056c2f569112103217cd0
  | 6, 27 => 0x9cc5595644cd322142751ca52b119101190489658d3d09d2320c200d020054072002e245625848d
  | 6, 28 => 0xc85b0496b48cb50681a2716a0d009024150cc55068d61045e2e9694d04e5a167054b11043019966
  | 6, 29 => 0x2c07808c125d0275a844058153f083068b25cd720c859069710f8271c970054275bd6e1056d2c16c
  | 6, 30 => 0x5702720c090483d0b815344c01ac091a830059781d415049775d8652c4271b81a5d504024093f894
  | 6, 31 => 0x1a8775f8301b534024321c8b75f50a5f0a10c8905ed372380931cc63845c270f24917a18c2e5e409
  | 6, 32 => 0x28047154ec2d44e6001500080280d73ac120497f3e0d61044e4048d3503c1007b0ecdd0c8fe36c09
  | 6, 33 => 0x60ca8608ae424d9055814a92f34cf00b891100bf0c0b40249b054150540a294124f48b0b4272a517
  | 6, 34 => 0x138321058b6281a6244e620270d8f261c320cc663b441619200247b22c9826185048ba4bc7234184
  | 6, 35 => 0x4b9895a4c20244e0b827258a90584e1385e2458e2348b2c81d6358c5586409c2e2b8ec02c8c164be
  | 6, 36 => 0x2042009c07645620d0093181a024a90f06c47412198d23e40011c161701516c9f6403063cb85fcc5
  | 6, 37 => 0x1814c13999660400b85f65d961986c1d4b20b8de0a19509d9433c942d99309c3216432648834d015
  | 6, 38 => 0xb455364280a0166809b46d9f2a4440284e1399e6759c0480949409285441999b1545109c126689c
  | 6, 39 => 0xb5a4104290a4b54dc5509c662d88009c0968cba048276390509c4768844404e908da12145504917
  | 6, 40 => 0x4a9061048a0246602cbf308fe4ac091dd2f068a502519231a535cf84f492410093506f2805f3cc16
  | 6, 41 => 0x24092fc340c1ad6b0a10e0a96ad010f409105176a9a94bd0a055a809da70240969827074404241a
  | 6, 42 => 0x1382d5604c225111104117c0908c12138ed10412119446bc4e191ae0240b2f9334c81a028a80f04e
  | 6, 43 => 0x21c6d3487e6d012198cf1301509c5c48db36c86009db10a82a054eb6c0b54b815058c14748405499
  | 6, 44 => 0xc86546cdd6e427025b80545536c48558411786d6ddb64d1b5204c54057a0b085074272fc9f10441
  | 6, 45 => 0x2112f1542e27c09080302004e2d08e6f027054413ac126ecb6491aa0546609c09308ca33cca6e8de
  | 6, 46 => 0x39dbe0248546c272609c1982e2643209c66049bd14c273641609c553c0852a4662281521c7800015
  | 6, 47 => 0x2c0eb70c307095608d06705c021cfe2d8ec1dc272ec8c618a7204926fd041182e1143210c1531d37
  | 6, 48 => 0x4e2a52a1046f33c3d154c2058bd45c7d0250a71828048be340b1714660b9c42b81d11db6
  | 7, 0 => 0x3f1dc76d58769d9069ca7605575dd6755d474dd2745d073dce73427731cb72c2e7281a0b5c9721c7
  | 7, 1 => 0x55ec0b5eb7a9e9069e80b9d00242d79c0935809799e5791e3049e2785e074c2e77c27069de055dd
  | 7, 2 => 0x7e0417ddcf055f77d9cd069f509df47482d559f3755f27c41a7a81a7c0fc7bdee7b5cc0b8277302e
  | 7, 3 => 0x7902d0ba007fc2e7441a0b82e781cb09dfe7c9fd165fc069e53f1e47edfa069d2049f909de90b41a
  | 7, 4 => 0x8402783df276a0e835d97ca0c7f44e0b8277b20b82a098206681dec818278160480e02762010b9ff
  | 7, 5 => 0x9c2786a19789d6111ee1102d862178580979815049cf7b6150b827850557382d84c127402d84a11
  | 7, 6 => 0x155fb05608562210ba2073027055e68261f87a01740090b90f72e1d7c01a09c090b8668700986e00
  | 7, 7 => 0x89df276c2e82e1d101ca111d589dc9899f93f01a89455780278922309e22740417744e7c4270b81a
  | 7, 8 => 0x9dd6810278c8328c6308bdd584e2e8b5d573c277fe2c8ae1906a05858098aa29068408a01a81de3
  | 7, 9 => 0x81e08728158781a78df372a3d8f0278ee3a81a3985238728098ddf88da3584a1316634025ff87e33
  | 7, 10 => 0x87027069cf915620b42e7adfc744277602e912439085975641861e19002e8f5e3069c77f63f8f9d9
  | 7, 11 => 0x92c277664a1044109c2e8a2497ede00682e8e827562199202776647919d609e2c7849d09c2709c1a
  | 7, 12 => 0x8a25394a5109dd0068099424f7560709dca83a19939d0935d00b41a81c1a0242e81044024270264c
  | 7, 13 => 0x9c270684e938277a5d3765f29625713a0c832567f2557fe54784667c4e17646609e2f761d87ee1b
  | 7, 14 => 0x9022f0265d06a3d971f206a5b7fe2764c27049d213a070b844049ec969da111d6879d073a5989c09
  | 7, 15 => 0x8082d982398e9d586e3a09e5c7404e7ec1a7962b7a01a105f181a5f100d613827979dd8fe199460c
  | 7, 16 => 0x7504078604872239341a0242e055ee902075582e025fc825cb98956791da100097d02706a6173c27
  | 7, 17 => 0x9a63f09e527466815604769c974e4a8be6779df209e1f049df5266609e65911d0991ec069e898c59
  | 7, 18 => 0x9c4fc7ede071c1a8ba707de6f8526e559ff1042d9b440111580ba22069d09b1d89aded9a8d686a0c
  | 7, 19 => 0x75a751042e09c2772a299d2737842709c099ca05068091a1d07b1e47626a7a2463f1e609c2e06812
  | 7, 20 => 0x7e4278384109e079ae0c43e777d1d209dec7ca0389e4409cd677dd509dcc78e069d84e979ec7b61d
  | 7, 21 => 0x9f21a74409069f89edd19da079162604a7a81e5a09c1a09dea069ce7f5ee7f2798b8099e1de055d4
  | 7, 22 => 0xfde2885ee1665f9f9e6105d99f6090b9fd78e3b90c1a8e827741ca889d858a44915da801cd789da
  | 7, 23 => 0x8b1e006962732089004e961d39da687f67f761d88aa0c026007c95d7b1d509dc91f1f90b9580b841
  | 7, 24 => 0x56240055ca76dee0b41a97a197ba4b8981a0b8409e27a024277c5ff0ba3a09c4e06a3a930150b647
  | 7, 25 => 0x1561884e2e81c3f7928209e6e05681068097964a7fc0906a250261ca0205069e37541a81dac8e841
  | 7, 26 => 0x9c1a7423a74a5d2742e87a19819f5839f88302e13844a0c2d0482709dd97f62774812768447fdfd
  | 7, 27 => 0x93844936870b84e84de9741e409c5590055026857ee86069ff72608a1661781fb9f81aa1260855e5
  | 7, 28 => 0x7f644901dd811ff8660672a4f8a02e068099a1e309c278f5d77bdca75c4e13840049d85602706815
  | 7, 29 => 0x9202d069da87a8804a198dc660544075c2e7542e102255624e9324b8bc2d09c2e0ba520682e1a22f
  | 7, 30 => 0x242d735d909c667ae0e0b827761f10682786dd286e51731d57428a956898b4090fe310b6461641a
  | 7, 31 => 0x75e08784099382784e1509c1a0261309c099422f06958166160b8156b02781a447e65c9fc278ade5
  | 7, 32 => 0x8642e9a82e86a8c9ddd09a5f20ba07a2c2d02459731d19c02e8a0157320c198660681a7be0451027
  | 7, 33 => 0x8502e069ca9a1d00263aa1827782787863909c276b02781a51919dda38277c2380b82709e000568d
  | 7, 34 => 0x19a6b025c7025d87768e7ddec7b00909dd00484009c1a765fe0482d74e478a245726288304177e02
  | 7, 35 => 0x902117a0270ba0f0682e0b634155561642d7b20e048270684e889cc7742709e5e7c8279626c98c09
  | 7, 36 => 0xa48277ba9196a7296dcc9c1ea765d8791ea5d8667660787859756067ba758ba9009e3aa3e0784e2d
  | 7, 37 => 0x918667f644a4c127f41290c1a156779982d8e5c709d0fa39ff775d509c407b0270681a0b5db02427
  | 7, 38 => 0x9de27542e1382e930400b5d58a070756040b9db06a5ba540978694054418e2800b5fd9ee5f09e65
  | 7, 39 => 0x72a0c09c2e06a1c8d62d785d1742470682e738277725504830a429109c2e74e488b1c883059139d7
  | 7, 40 => 0xb8090b60a9c41a764093f1ff821ff06a37741d081e750b41a8ede309e3a09e4a09dea7420c72827
  | 7, 41 => 0x9dff91e0893df2274277a05589de80242ea5a4089deca442710466574417bc1a155d0068400b625
  | 7, 42 => 0xa61dc92dd0981f18e9de0e5e374409166019281a0541a74027155ef730558969713a66798660b619
  | 7, 43 => 0x1668378e310ba07840551021906a27769fc069ac09c1a1542d09e3aa19fc8ea2709c2d9860781466
  | 7, 44 => 0x8221885de094827216407f65c849e50b43098e0a1665909cfc9581293c1aa402d0b4270b82d0ba04
  | 7, 45 => 0x55c789dd064dd8025d609dcb902309f1d0a35d106809165da5da257c68806809069c9111cc02613
  | 7, 46 => 0xb5c8a39dc0260b7fde781c270b5f7915e52169a068277ac2788a195843f8c42e7465da64591665b
  | 7, 47 => 0x7dde7025d0165e1049d4902250ba15879cc7ae9d7700978d580b8155625ea71cb821ca10632a6c1a
  | 7, 48 => 0x8bc1a1024e0ba760b5d58e8fc76c1a13a110b9ac0b9f57320ca48270b82e102020b9d9761e41561b
  | 7, 49 => 0x9c660b9d609dda902077de047744e7ae4173c2e054fc8ba660681a775ac8f82e025de75e7d94a58
  | 7, 50 => 0x961c909c2775608101f0100097b1d2a082d82c278a61190257788597f05590de4824098c02774602
  | 7, 51 => 0xa79d30b81a7b02e0264a558277602da2c2e0b60e7320e1641a731e1101f59dc2e09dcc0c8277ca1f
  | 7, 52 => 0x8ec1a72dd31042798a930b80973e56a481a8a25474055809cf024277c9d8a7688a7e197fa2e76a53
  | 7, 53 => 0xa89d67ac098ca3d81e7b81c2784621a220fa0dc909de60b82e9721904aa106aa0759e9589dc745ff
  | 7, 54 => 0x8a9d27b1d573c150fdf209c4e101c955859765d27625e02604a501a755fd760598c5d809e1b7e427
  | 7, 55 => 0x741cea8e6595dee88219915f2984668b01a7921c7224009e0c069f209cfc75c277402d939fc1564e
  | 7, 56 => 0xb42e155d084228055e30ca4402619928557a5db725ca7d459110448daa48de407e0097882d7842e
  | 7, 57 => 0x7a82d79a1f86608729ef0ba59731cf0b8440c1cb048558844e09c1aa964b7f5ea04a807487c09e0a
  | 7, 58 => 0x7661c9741a7fde71f2747981a0263ba2a5b10015561cf792387f0412767d73d5883dca0b9d67a5e2
  | 7, 59 => 0xba47a424f049f7965f472a5885c270242709e4d8642d104e17582d7b42d024270b82d069e574009
  | 7, 60 => 0x7a812111d006a1885de25582e024273f01a7fe629285909e2d78e1c069e87521309e71a11ca9e25d
  | 7, 61 => 0x682777c447ee0809dfb7423a1984109c278641a0ba4c3f20c09c1a7929576a04a6c09199ec1102e
  | 7, 62 => 0xba2709e285601a09c27a39e382e427f1fa84e0c9722b3f2257c82e06a1f8e1f6778fc889da7fa8d
  | 7, 63 => 0x8bdd209dd1975ea73162725eb7a81a8065b05619a99e0770667f19391c15761fb75c0993dd087272
  | 7, 64 => 0xb827110129a9db0561a105da9a5cc1982e09c153584076009795e88982ea9c277b01209c3f1022f
  | 7, 65 => 0x69619040981e299cc4084e2e999d48a260a6d580ba3e0b441765f10b4328be050b827024fc72e99
  | 7, 66 => 0xb9d88542e8184009c150482e055ca09dee878309628809df809c0976561725fba9e44850277e466
  | 7, 67 => 0x766130b41a0b8e18e1ec0241a09e0c9641a9827a1048509d0f89c279ca87818277add20259306a75
  | 7, 68 => 0x9682794c2d09de00b815102940b84e820098962a55a2c1544013a2735a0e881d98bde28d5f776409
  | 7, 69 => 0x749ff80e089d1c789c2789e56832a8930277843f951e4199d60681209e2976259a4c0909e0489625
  | 7, 70 => 0x7b0277ae1b0fdcf7a63d755d58b4270241a0495897c4e04a4435a1978619740270b82e72a4309e4a
  | 7, 71 => 0x831e691e3b825ec830418963a746800b9d57fdf109c097a1d6729f0aa5cc97840025d909c2776041
  | 7, 72 => 0xaa9ca358277d5d5759ec0b9db0261b7e41a741ea09dcaa0de174041766883f1ee7b8668860438674
  | 7, 73 => 0x6958aae2c09e407f5e8725fd06a1d09c390b64693a3a09e1506a078aa138202e0264a7ca67a323a
  | 7, 74 => 0x8e9e6a3427a642e935fd99619102408c60680dd075a8a02459025dd0b82d73c5909dcba25f2199e8
  | 7, 75 => 0x8a2227b4279b1e206a829ac2e8ea137ceac38686069e1889e17402e09c2e8121c9861885de679e60
  | 7, 76 => 0xb8668361809c279c82705652a0c2e0ba51825f7512938702781df4749ca09c3f7f0277ba1fab5ec
  | 7, 77 => 0x26770b9ca779f2155d7abe137fe4e89e739343fa4c2eaba3f7adeca58448e64478dde755fd0244e
  | 7, 78 => 0x8e41a3f1f27c9c881a1f81c320b41a7cdec0b9ec04827838121664593eb078e288c49d7643f5609d
  | 7, 79 => 0x8c827732b11042786a407864009c1aa4012a75da0685987027024660b9eb43dfc0fc278142e04859
  | 7, 80 => 0x69d506827741d60267671dde0b827166989704073c2d8ae260241a7844409e877b02e0681a7c5d9
  | 7, 81 => 0x900279cc2772a68026138b9cc09e061a01209c270b9dc1019343e8a06a548165a78e5909dcc0b5f2
  | 7, 82 => 0x1643f7b0090482706a6a09c5975a8a09e69728277602e8e81575c277e0411106881239101d006a06
  | 7, 83 => 0x1022e769caaa41a0b9f506a900260c779fb87a077304e8201a7ca5809e80068fc13812854fc7f5e3
  | 7, 84 => 0x8664a7fc66740418b82e101587c6947c9e39399375e277a17678c4009e0c9382e731d98520609dca
  | 7, 85 => 0x3583f81e2f7f02d760408668c09c407a2987b0270242d0b9fe8be4c92e38025d1919dd025f00b5dd
  | 7, 86 => 0x9e3a760271023a86e0696a94770270b644939d7754157a8270ba1c938d6154275123509ddd9ee6e
  | 7, 87 => 0x8dc30756a38582773c2e74e0675c2eaca279102e165d97205971c5509c1a864591562a7663974c55
  | 7, 88 => 0x3580978c2d79209ab9e506a1d1123a0b9eb1115d86dd10ba5172809955d01644e9665f809d06b01a
  | 7, 89 => 0x7e4279f81a0569391c1a0b4278163e09dfb049ef8c647069d49842d75c1509e0704a4a7402777637
  | 7, 90 => 0x106b39002d865ea7f225024410b608795fa7ca355620176a447ee329e81a77de7105e2741d510603
  | 7, 91 => 0x90027199d6725de0b69aacdcf7d62219a8173dde0fd589b01a741f2792279fd587b66b09e2f7c1dc
  | 7, 92 => 0x96a1b771ee0568688dff9c8097f02e765d18121709c097a9d87f8128e81a0ba4674a0909c2e81e19
  | 7, 93 => 0x9e4e055fd9001a7dc128881a84dd00b6118295883c270ba0e9dc1a7c8277442e105d1749ec09e44
  | 7, 94 => 0x7701a0b9eca42b4054276b250055e40268a0b9ea025d20b8440ba8e960418ba0b199e17aea03f009
  | 7, 95 => 0x76e078e8270684476dd843c2709d5d73027756271100958a1c9946609e8da4a9d861c980c098c427
  | 7, 96 => 0xa55fb9141597e4109e0778666896405104e8f90f828128701a15427821fc8ddfc1562909e2806aab
  | 7, 97 => 0xb81572a7693a3aad63b788278ea2d8642775dd30b9ff74a3e0fdd099e418462783a228d44187e44
  | 7, 98 => 0x80d56199da895ec838328bdd58201a3f2067f6808fab009e537b9d9069ee78c27054669d5d509dd7
  | 7, 99 => 0x9502e049ec104270b41a761e489dfd762437f5dc732537da2791c1a105e177604a0e3980a2576607
  | 7, 100 => 0x9e190b8fc74dca7d5fc0c2a187a699f02e7c440781cc0b5c90b82ea545906a19959ca84dce86558
  | 7, 101 => 0x9de2a920809c6606a39069d58320c09c4e13a060b81290a041062e81df10ba3d7ae040242d76027
  | 7, 102 => 0x7867b025e10265b64c2d8a1da75a190b84076809771d0741eb73c401540989c1a55aa5aa01a7623a
  | 7, 103 => 0x9b02d7fe4a795e80b9cc829e07cc4e86c9d74a517a04ea501a77dd07fc277fd5d7425d874277901a
  | 7, 104 => 0xa9291831de3f02e09cfc8082d
  | 8, 0 => 0xb12b7afa46ae2b6b0ec1b081ab06b7166c00b81aafebeaf6b6100270babcaec2eadabaae6b8adeb6
  | 8, 1 => 0xb2eb98b6c6b16ca8cac9adc271002709ebdb202db1ec6adabbaeec409ebfab42d9a2c4af2c5ad2c0
  | 8, 2 => 0xaf2c2af2ceb02ccb1ab9b3427b22b909eb7166cdb266891accb2ac40babfafab4afabfb06bcb2427
  | 8, 3 => 0x91abcadebeb32b4b381ab1eb6b1ec60bab4b02c9b202709ebc9181aafc1a166bfafe2db0c598c82e
  | 8, 4 => 0x26b8b3c409a2bcaf6c4b0c09af62db36cd0bac0ae42eb2ebcb22460b427aeac9b0c2eb2ecbb2aca
  | 8, 5 => 0xafe46adc1a0b6c79a2bcb102eae427b36bdad859aeebcb02cb0baca0b81a8caba0b427ab6cf91ac6
  | 8, 6 => 0x9c27ad2c0b204006ac8aeacab241ab32ba0682eafec9166bcaf42e0babbae6cfb3ec809c2eb0ab6
  | 8, 7 => 0xab6c909e2d0242eb1ab6102b6b3ec8af6c9afec8adeb709e680b42eb12cfb2ac5026c10babaadebc
  | 8, 8 => 0xb26b6b06cb09eb6068598b6ceadc2709ebeb22bdadaccaf2b6b22bd09c1ab26bbad2c10ba320bab6
  | 8, 9 => 0xb2ecaaf2b40baadb26bab26bdb06c791aceb04409182d0b82eafeb991a32b1ac60b827b0ac50bab7
  | 8, 10 => 0x681a0b440b26c7afabe09ead9a0408b6c4b3ac61642eafecdb2246af82e9a0270baccb301aaec40
  | 8, 11 => 0xbac8b16cbafeca09c27adebcb02bc0681ab1eb9b402e09e6809c2706accaf6bb0682eb0abb8cabb
  | 8, 12 => 0xb102eaf6c0b2ec1ae2cbb2acab26d0afecfb345991abb0ba2db1ebeb1409b26c70b81ab0ac0adebf
  | 8, 13 => 0xb42ce0b668af2c40bac8aeeb7b2c1aae6bd0bac9b3a328b6c1afeba09eb4b36cdaf2c5ae2c8ade68
  | 8, 14 => 0xb0ecfafecf0bac8af6bbafab40bace8c82eaf41ab3ec98cac906ad0adac0ae2be09e2dadebf06aba
  | 8, 15 => 0x91ab6b1ec3b1ab6adab7b1c2e0680906827ade46b2427b2eca06abeae2ba1642706827b382eb141a
  | 8, 16 => 0x8b427b02b6b2246b42bfaf6c3af2bbb36b60b6ccae6b6ad2bfadeb7af6bcb26b9b2ec0aeaca09ecd
  | 8, 17 => 0x682eb26c30bac8b14271642702427adecf102ba0babdb02c8b1abfb3eadaeebcb401ab36ceaeeb9
  | 8, 18 => 0xab66806ac2b302eb32c8ae02e91ac9026c9b041ab02b809eb4b3eccb42ccb02c609ec6aeebf91abc
  | 8, 19 => 0x91abb06a2d0bab6afebeaf027adebfafc2eb22b8b0632b16c5aec1a09eb7adebdb3ab6ad02e8b6b7
  | 8, 20 => 0xb06ca06abc0bac80babfb1eceb3ac606827b16bc91ab6af6b7102bcaf2c109ec906ac0b0c2eb16d0
  | 8, 21 => 0x26bfb3ac9af2cdb242eae427aee2d91ac2ada46b36c006ac8af82eb3246b1ab891ac306ac906acb
  | 8, 22 => 0xb3c2d102adb02b606ac10babcb42cbb2ac8b3abb1641ab06b4afec9b242eb02adaf64609c40b0ecc
  | 8, 23 => 0xae6c2ab42e09c1a0bab8afabdb0027b1646adab6afac3b1ac1afe2dafec8b0abcaf2bcb36b6ae6b9
  | 8, 24 => 0xbac5b282706ac906ab716409b3c1ab1ec7af6329a02e8b6be0bac4adc27102bfad809af027adeb7
  | 8, 25 => 0x102cbb1a32b281a09ec0b3427b1ed010268aeec9b12cdb42cbb0aca09ebdafc1a8c81aaf01ab1ecb
  | 8, 26 => 0x9c1a9a2ccb16c4068279181a166cfadeb90bac3b3409b241a09ebf0b81ab3ab6adac91002791ab7
  | 8, 27 => 0xb32ceb0427b1ac0ae81ab42cfafebfab6bbb142eb1459b0ab7b3e32adc1a102b8166b60babfaeac0
  | 8, 28 => 0xb3ac2166cead81a0baad0b81ab02b7b32adb42bd166c9b3c2eaeebb06827
  | 9, 0 => 0x10059164401644010059100591644016459164591644010059164591005910059
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 2 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 5 => checkCutEntry dom_55 roots_55 6 s ws hint
  | 6 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 7 => checkCutEntry dom_23 roots_23 5 s ws hint
  | 8 => checkCutEntry dom_30 roots_30 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 117 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 117 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 48 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 80 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_80 : ∀ i, 80 ≤ i → i < 96 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_96 : ∀ i, 96 ≤ i → i < 112 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_112 : ∀ i, 112 ≤ i → i < 128 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_128 : ∀ i, 128 ≤ i → i < 144 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_144 : ∀ i, 144 ≤ i → i < 160 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_160 : ∀ i, 160 ≤ i → i < 176 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_176 : ∀ i, 176 ≤ i → i < 192 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_192 : ∀ i, 192 ≤ i → i < 208 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_208 : ∀ i, 208 ≤ i → i < 224 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_224 : ∀ i, 224 ≤ i → i < 240 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_240 : ∀ i, 240 ≤ i → i < 256 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_256 : ∀ i, 256 ≤ i → i < 272 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_272 : ∀ i, 272 ≤ i → i < 288 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_288 : ∀ i, 288 ≤ i → i < 304 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_304 : ∀ i, 304 ≤ i → i < 320 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_320 : ∀ i, 320 ≤ i → i < 336 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_336 : ∀ i, 336 ≤ i → i < 352 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_352 : ∀ i, 352 ≤ i → i < 368 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_368 : ∀ i, 368 ≤ i → i < 384 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_384 : ∀ i, 384 ≤ i → i < 400 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_400 : ∀ i, 400 ≤ i → i < 416 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_416 : ∀ i, 416 ≤ i → i < 432 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_432 : ∀ i, 432 ≤ i → i < 448 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_448 : ∀ i, 448 ≤ i → i < 464 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_464 : ∀ i, 464 ≤ i → i < 480 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_480 : ∀ i, 480 ≤ i → i < 496 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_496 : ∀ i, 496 ≤ i → i < 512 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_512 : ∀ i, 512 ≤ i → i < 528 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_528 : ∀ i, 528 ≤ i → i < 544 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_544 : ∀ i, 544 ≤ i → i < 560 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_560 : ∀ i, 560 ≤ i → i < 576 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_576 : ∀ i, 576 ≤ i → i < 592 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_592 : ∀ i, 592 ≤ i → i < 604 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 592 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 604 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288))))) (range_split (range_split (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 (range_split z6_416 z6_432)))) (range_split (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 z6_544) (range_split z6_560 (range_split z6_576 z6_592))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 48 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_48 : ∀ i, 48 ≤ i → i < 64 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_64 : ∀ i, 64 ≤ i → i < 80 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_80 : ∀ i, 80 ≤ i → i < 96 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_96 : ∀ i, 96 ≤ i → i < 112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_112 : ∀ i, 112 ≤ i → i < 128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_128 : ∀ i, 128 ≤ i → i < 144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_144 : ∀ i, 144 ≤ i → i < 160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_160 : ∀ i, 160 ≤ i → i < 176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_176 : ∀ i, 176 ≤ i → i < 192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_192 : ∀ i, 192 ≤ i → i < 208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_208 : ∀ i, 208 ≤ i → i < 224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_224 : ∀ i, 224 ≤ i → i < 240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_240 : ∀ i, 240 ≤ i → i < 256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_256 : ∀ i, 256 ≤ i → i < 272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_272 : ∀ i, 272 ≤ i → i < 288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_288 : ∀ i, 288 ≤ i → i < 304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_304 : ∀ i, 304 ≤ i → i < 320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_320 : ∀ i, 320 ≤ i → i < 336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_336 : ∀ i, 336 ≤ i → i < 352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_352 : ∀ i, 352 ≤ i → i < 368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_368 : ∀ i, 368 ≤ i → i < 384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_384 : ∀ i, 384 ≤ i → i < 400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_400 : ∀ i, 400 ≤ i → i < 416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_416 : ∀ i, 416 ≤ i → i < 432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_432 : ∀ i, 432 ≤ i → i < 448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_448 : ∀ i, 448 ≤ i → i < 464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_464 : ∀ i, 464 ≤ i → i < 480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_480 : ∀ i, 480 ≤ i → i < 496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_496 : ∀ i, 496 ≤ i → i < 512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_512 : ∀ i, 512 ≤ i → i < 528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_528 : ∀ i, 528 ≤ i → i < 544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_544 : ∀ i, 544 ≤ i → i < 560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_560 : ∀ i, 560 ≤ i → i < 576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_576 : ∀ i, 576 ≤ i → i < 592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_592 : ∀ i, 592 ≤ i → i < 608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_608 : ∀ i, 608 ≤ i → i < 624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_624 : ∀ i, 624 ≤ i → i < 640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_640 : ∀ i, 640 ≤ i → i < 656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_656 : ∀ i, 656 ≤ i → i < 672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_672 : ∀ i, 672 ≤ i → i < 688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_688 : ∀ i, 688 ≤ i → i < 704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_704 : ∀ i, 704 ≤ i → i < 720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_720 : ∀ i, 720 ≤ i → i < 736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_736 : ∀ i, 736 ≤ i → i < 752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_752 : ∀ i, 752 ≤ i → i < 768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_768 : ∀ i, 768 ≤ i → i < 784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_784 : ∀ i, 784 ≤ i → i < 800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_800 : ∀ i, 800 ≤ i → i < 816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_816 : ∀ i, 816 ≤ i → i < 832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_832 : ∀ i, 832 ≤ i → i < 840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 832 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 840 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400))))) (range_split (range_split (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496))) (range_split (range_split z7_512 (range_split z7_528 z7_544)) (range_split (range_split z7_560 z7_576) (range_split z7_592 z7_608)))) (range_split (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 z7_720))) (range_split (range_split z7_736 (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 z7_832))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_48 : ∀ i, 48 ≤ i → i < 64 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_64 : ∀ i, 64 ≤ i → i < 80 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_80 : ∀ i, 80 ≤ i → i < 96 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_96 : ∀ i, 96 ≤ i → i < 112 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_112 : ∀ i, 112 ≤ i → i < 128 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_128 : ∀ i, 128 ≤ i → i < 144 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_144 : ∀ i, 144 ≤ i → i < 160 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_160 : ∀ i, 160 ≤ i → i < 176 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_176 : ∀ i, 176 ≤ i → i < 192 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_192 : ∀ i, 192 ≤ i → i < 208 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_208 : ∀ i, 208 ≤ i → i < 224 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_224 : ∀ i, 224 ≤ i → i < 239 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 224 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 239 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 22 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 22 → Z 9 i = true := (range_split z9_0 z9_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 1 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 10) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
  · exact fun i hi => z8 i (Nat.zero_le i) hi
  · exact fun i hi => z9 i (Nat.zero_le i) hi
  · exact fun i hi => z10 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist xsM ∧ ws.Perm zs := by
    refine ⟨xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = xsM
  · subst heq; exact noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) pairsG (by decide +kernel) hrun'
    have hbad := proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

end S_63

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (6288207056239669248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [4, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [11, 7]⟩, ⟨.not, [12]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [14, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_63, Avail mask256 roots_63 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_63 hfan 0 roots_63 roots_63 rfl hsup0
  set out := (execN C.gates roots_63).getD C.output 0
  have hout : out &&& dom_63 = goal_63 &&& dom_63 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_63.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 64 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_63 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_63 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_63).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_63)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_63).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_63 &&& mask256 = dom_63 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_63 = goal_63 &&& dom_63 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63, hout]
  have hncT : ¬ IsConst dom_63 goal_63 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_63 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_63 roots_63 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_63, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_63 roots_63 0 roots_63 from rfl) hwsD
  have hL := low_63 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_126942__k11_aux

theorem PEqualNP.Outside.V_meta_126942__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6288207056239669248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6288207056239669248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126942__k11_aux.upper, PEqualNP.Outside.V_meta_126942__k11_aux.lower⟩
