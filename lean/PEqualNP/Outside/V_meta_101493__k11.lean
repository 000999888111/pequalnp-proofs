import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101493__k11_aux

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

def dom_78 : Nat := 0x55550000000000005555
def goal_78 : Nat := 0xffc0ffc0ffc0ffc0c000c000c000c000ffc0ffc0ffc0ffc0c000c000c000c000
def roots_78 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 6 0]

def dom_113 : Nat := 0x30003000300030003000300030003
def goal_113 : Nat := 0xffffffffffff0000aaaa000000000000ffffffffffff0000aaaa000000000000
def roots_113 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_94 : Nat := 0x555555550000000055555555
def goal_94 : Nat := 0xffffffc0ffffffc0c000c000c000c000ffffffc0ffffffc0c000c000c000c000
def roots_94 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_118 : Nat := 0x550055005500550055005500550055
def goal_118 : Nat := 0xffffffffffffc0c0c0c0000000000000ffffffffffffc0c0c0c0000000000000
def roots_118 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffffffffffff00aaaa000000000000ffffffffffffff00aaaa000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffffc0ffc0c000c000c000c000ffffffffffc0ffc0c000c000c000c000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffffffc0c0eaea000000000000ffffffffffffc0c0eaea000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffffffc0c0c0c000c000c000ffffffffffffffc0c0c0c000c000c000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffffffc0eaeac000c000c000ffffffffffffffc0eaeac000c000c000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_78
def pairsG : List (Nat × Nat) := [(6, 14), (6, 70), (8, 72), (10, 14), (10, 74), (12, 14), (12, 76), (64, 72), (66, 70), (66, 74), (68, 70), (68, 76)]
def r1sG : List Nat := [6, 6, 8, 10, 10, 12, 12, 64, 66, 66, 68, 68]
def r2sG : List Nat := [14, 70, 72, 14, 74, 14, 76, 72, 70, 74, 70, 76]
def mpG : Nat := 0xfff
def pool6G : List Nat := [72610822360648]
def xsM : List Nat := roots_78.map (· &&& dom_78)
def goalM : Nat := goal_78 &&& dom_78
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3d96df3c
  | 4, 0 => 0xb8cb76a6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x505000000000000050508888000000000000888954000000000000015402020000000000000202055550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 79 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 5 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 5 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 5 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 5 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_78 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_78 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_78 == dom_78) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_78 goalM u ys) : RunD dom_78 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_78 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_78 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_78 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_78 roots_78 goal_78 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_78 goal_78 := by
    have h0 : isConstB dom_78 goal_78 = false := by decide +kernel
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

end S_78

theorem low_78 : Lower dom_78 roots_78 goal_78 5 := S_78.noCircuit

namespace S_113
def pairsG : List (Nat × Nat) := [(16, 80), (17, 49), (17, 81), (32, 96), (33, 49), (33, 97), (48, 49), (48, 112), (64, 80), (64, 96), (65, 81), (65, 97)]
def r1sG : List Nat := [16, 17, 17, 32, 33, 33, 48, 48, 64, 64, 65, 65]
def r2sG : List Nat := [80, 49, 81, 96, 49, 97, 49, 112, 80, 96, 81, 97]
def mpG : Nat := 0xfff
def pool6G : List Nat := [71541827133520, 71610278170720]
def xsM : List Nat := roots_113.map (· &&& dom_113)
def goalM : Nat := goal_113 &&& dom_113
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x33225868
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c00000000000c000c0000000300000003000000030000000300008000800080008000800080008000b0003000300030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 114 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf80c7c36f00
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xafa5d7c76fad
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_113 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_113 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_113 == dom_113) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_113 goalM u ys) : RunD dom_113 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_113 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_113 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_113 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_113 roots_113 goal_113 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_113 goal_113 := by
    have h0 : isConstB dom_113 goal_113 = false := by decide +kernel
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

end S_113

theorem low_113 : Lower dom_113 roots_113 goal_113 5 := S_113.noCircuit

theorem low_94 : Lower dom_94 roots_94 goal_94 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x555500000000000055550000, 64, 80)] (by decide +kernel) (by decide +kernel) low_78

namespace S_118
def pairsG : List (Nat × Nat) := [(6, 70), (16, 80), (18, 82), (20, 84), (22, 54), (22, 86), (32, 96), (34, 98), (36, 100), (38, 54), (38, 102), (48, 112), (50, 54), (50, 114), (52, 54), (52, 116), (64, 80), (64, 96), (66, 70), (66, 82), (66, 98), (68, 70), (68, 84), (68, 100)]
def r1sG : List Nat := [6, 16, 18, 20, 22, 22, 32, 34, 36, 38, 38, 48, 50, 50, 52, 52, 64, 64, 66, 66, 66, 68, 68, 68]
def r2sG : List Nat := [70, 80, 82, 84, 54, 86, 96, 98, 100, 54, 102, 112, 54, 114, 54, 116, 80, 96, 70, 82, 98, 70, 84, 100]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [74861921067092]
def xsM : List Nat := roots_118.map (· &&& dom_118)
def goalM : Nat := goal_118 &&& dom_118
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd97a84a0
  | 5, 0 => 0xa2c26e8c
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x280028002800280028002800280028440044004400440044004400440044aa00aa0000000000aa00aa0000000154000001540000015400000154000200020002000200020002000200020550055005500550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 119 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe0c7391c36b500ffc000f83e000631ff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe4d7393c76b592ffd049fa3e245631ffadef
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 6 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 6 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 6 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 6 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 3 0) :: stateWiresD n (ids >>> 3)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 3 0) :: stateWiresS n (ids >>> 3)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_118 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_118 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_118 == dom_118) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_118 goalM u ys) : RunD dom_118 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_118 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
  scr dom_118 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_118 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_118 roots_118 goal_118 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_118 goal_118 := by
    have h0 : isConstB dom_118 goal_118 = false := by decide +kernel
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

end S_118

theorem low_118 : Lower dom_118 roots_118 goal_118 6 := S_118.noCircuit

theorem low_121 : Lower dom_121 roots_121 goal_121 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3000300030003000300030003000300, 64, 72)] (by decide +kernel) (by decide +kernel) low_113

def isoMv_110 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_110 : Lower dom_110 roots_110 goal_110 6 :=
  lower_iso isoMv_110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94

namespace S_119
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (16, 80), (17, 49), (17, 81), (18, 82), (19, 51), (19, 83), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (32, 96), (33, 49), (33, 97), (34, 98), (35, 51), (35, 99), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (48, 49), (48, 112), (50, 51), (50, 54), (50, 114), (52, 53), (52, 54), (52, 116), (64, 80), (64, 96), (65, 81), (65, 97), (66, 70), (66, 82), (66, 98), (67, 71), (67, 83), (67, 99), (68, 70), (68, 84), (68, 100), (69, 71), (69, 85), (69, 101)]
def r1sG : List Nat := [6, 7, 16, 17, 17, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 32, 33, 33, 34, 35, 35, 36, 37, 37, 38, 38, 39, 39, 48, 48, 50, 50, 50, 52, 52, 52, 64, 64, 65, 65, 66, 66, 66, 67, 67, 67, 68, 68, 68, 69, 69, 69]
def r2sG : List Nat := [70, 71, 80, 49, 81, 82, 51, 83, 84, 53, 85, 54, 86, 55, 87, 96, 49, 97, 98, 51, 99, 100, 53, 101, 54, 102, 55, 103, 49, 112, 51, 54, 114, 53, 54, 116, 80, 96, 81, 97, 70, 82, 98, 71, 83, 99, 70, 84, 100, 71, 85, 101]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [73835171893345, 73766905733190, 75957154301520, 42980868182321, 73882684973136]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 5 => 3
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd989fbd7ae2fac5c3ee9ee15
  | 6, 0 => 0xff3818ebd3ddc97064980b294114a7bd
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00aa00aa00aa00aa0000000000000000ff00ff00ff00ffff000000ff000000ff000000ff0000ff00ff0000000000ff00ff00000000c000c000c000c000c000c000c000c0aa00aa00aa00aa00aa00aa00aa00aa0000ff000000ff000000ff000000ffff00ff00ff00ff0000000000000000
  | 0, 1 => 0xf000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x453705645325432105
  | 6, 0, 0 => 0x4598706645982649821060453205
  | 7, 0, 0 => 0x4598206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff00cdb66da0000fffffffff0000ff0007ffc0000fffff8000000000f007803e38c00cdb66daffff00fff8003ffff000000000
  | 0, 1 => 0xfc00e0fe07f0303f01cf1c78e3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffb7efff7ff00006d5492a484925ff5497ffc924afffffaa48249048f007803e38c25cdb66dab6da00ab68003ffff92ab6d5b7
  | 0, 1 => 0xfc90e8fe07f0327f05cf1c78e3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
  | 5 => 4
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd2b51d07bc11c6ac8eb10ed33b488950
  | 6, 0 => 0xe1bfe3c066c2c4d1623d3b8f4c026c321b195de4
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x3004000000c0100
  | 6, 0 => 0x4000080000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 1 => checkCutEntry dom_113 roots_113 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 1 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 7) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
  · exact fun i hi => z5 i (Nat.zero_le i) hi
  · exact fun i hi => z6 i (Nat.zero_le i) hi
  · exact fun i hi => z7 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 14), (6, 70), (8, 72), (10, 14), (10, 74), (12, 14), (12, 76), (16, 80), (18, 82), (20, 84), (22, 30), (22, 54), (22, 86), (24, 88), (26, 30), (26, 90), (28, 30), (28, 92), (32, 96), (34, 98), (36, 100), (38, 46), (38, 54), (38, 102), (40, 104), (42, 46), (42, 106), (44, 46), (44, 108), (48, 112), (50, 54), (50, 114), (52, 54), (52, 116), (56, 120), (58, 62), (58, 122), (60, 62), (60, 124), (64, 72), (64, 80), (64, 96), (66, 70), (66, 74), (66, 82), (66, 98), (68, 70), (68, 76), (68, 84), (68, 100)]
def r1sG : List Nat := [6, 6, 8, 10, 10, 12, 12, 16, 18, 20, 22, 22, 22, 24, 26, 26, 28, 28, 32, 34, 36, 38, 38, 38, 40, 42, 42, 44, 44, 48, 50, 50, 52, 52, 56, 58, 58, 60, 60, 64, 64, 64, 66, 66, 66, 66, 68, 68, 68, 68]
def r2sG : List Nat := [14, 70, 72, 14, 74, 14, 76, 80, 82, 84, 30, 54, 86, 88, 30, 90, 30, 92, 96, 98, 100, 46, 54, 102, 104, 46, 106, 46, 108, 112, 54, 114, 54, 116, 120, 62, 122, 62, 124, 72, 80, 96, 70, 74, 82, 98, 70, 76, 84, 100]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [72731348848736, 72663234645574, 42031661862966, 72662897811536, 24439475822646, 24448099305486, 41877044744246, 72748527145032]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 4
  | 5 => 28
  | 6 => 50
  | 7 => 19
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd27ee730c8a0b81d74935bcb0bfa2ecb
  | 5, 0 => 0xefbf1a4dd0616469cbfa4398ca06f55fb6832713ad5d0a83a6962eab9e5e91899c410ec28fe0a6f77275d9046f9251ed64410df15c9ff3bc5a58edcf58979bae576884874cb2fb544b1e459241a7314840bb857533ba845d334865302b9a59162b6aabbe206d47701c34b7eb07403dda
  | 6, 0 => 0xe9573059d0616469cf097fc5cbfa0de6c9dcc0d1bcd9f177bc4450c1affe837ba83d884ca05686409f9ab8799c410ec2995d87ab9723e79b8870eb76870511b78262d16c779e0587767e31127275d9046a47a998685e78af5de9309555be0dc44f1910f24d2160bd4c19e6b84900c2cb461d3bb43632302c2f2285752cc3c1982c0bc92f29bc4947297cd64f2669a1e0260603dc25fc68e5233de51b1733ae0d16fdefeb1635a5140f9e98f908e7977b08e720220794ed70062913b104f3b3ee03b9f89f00bb9a42
  | 7, 0 => 0xfb022fcec9dcc0d1c4b9451a9f0900429c410ec277c76deb635d6ed160b05f565f4485974900c2cb44996c483b20f4e134e3af232faee1db297cd64f183a16db17d70c3014e06d2411fce60d
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa80aa80aa80aa80aa00aa00aa00aa0155555555555555550101010101010102aaaaaaaaa802a802aaaaaaaaa802a8015151515151515151515151515151515aaaaaa00aaaaaa00aaaaaa00aaaaaa01010101010101010101010101010101000000000002a802a80000000002a802ad5555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaa00000000888888880000000141414141414141414141414141414142222222222222222222222222222222200000055000000550000005500000055aa00aa00aa00aa00aa00aa00aa00aa0000000000000000015555555555555556aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaa000000015555010155550101555400015554000002a802a802a802a802a802a802a802ad55555550000000040404040000000000000aaaa0000aaaa0000aaaa0000aaab5401540154015401400140014001400000000002aaaaaaa800000002aaaaaaad5555555555555555500550055005500
  | 0, 3 => 0x88888888808080808888888880808081555511115555111155551111555511108888888888888888888888888888888d05050505050505000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0b54015401540154010001000100010002020202020202020000000000000000055555555404040405555555540404040
  | 0, 4 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a955015501550155015501550155015502aa22aa22aa22aa22aa22aa22aa22aa25555555555555555444444444444444420202020202020202020202020202021414141414141414101010101010101028a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8c4404440444044404440444044404440
  | 0, 5 => 0x155555555111111115555555511111112222222222222222000000000000000055555555555555555050505050505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x2850c242481c6414310040c20404
  | 5, 0, 0 => 0x61720b08060090954c0500958b080500920454050082c250050092c44c0500a14338d500920708050082c20405009212080500a20b09150050cd080500521008050082cf080500538d300500a1482c25
  | 5, 0, 1 => 0x50c8080500a2482c250050cd6c05009202680500a24809550052c24c0500a2482c45000143080400920b080500920b199500920b10050090cb1005
  | 6, 0, 0 => 0x2482cd080624840b080614920b080614b38d4c062892ce353624b38d30060050ce340525e20b080624834254061482ce08062482c2019628920b39d628920b38262482c201c624b3424c061482cd6c06
  | 6, 0, 1 => 0x92c24c0500920b100524340e340614320e340620e35544062482e408062482ce8c062482cd880628920b080628920b38d62890cb38d62482e1740628920e355620b35b44062482ce80062482ce7c06
  | 6, 0, 2 => 0x2482e835c62482e708062482cd6c062482c210065c920b080624835b54062482ce100624898b080624894b080600920b08050090cb080560920b08062482dd6c062482c26c0600920254052482e13406
  | 6, 0, 3 => 0x2482c6080600a2482c25
  | 7, 0, 0 => 0x24840b38d01c000920b08050082ce35101890c82ce34072482ce35d01c920b38d080700a2482ce358920b9ce3407a8920b38d01d72482ce34072482ce340a5c02482cd080624894b38d01c920ba0e340700920b38d01802432ce3406
  | 7, 0, 1 => 0x24838d540600920b35b018a2482ce3407
  | 8, 0, 0 => 0x2482ce3406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 40
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1f07c0f81f3ff8000e01c03001ffffff81f3ffffff1fe3fc001fffc0ffff0000000e01c03ffe0000007e0fff8000000000
  | 0, 1 => 0x631ba00003c06318f31e630f0631ba3746fff8000fc0003001f07c0f81f0007fffffffff001fffff00000007fe003ff80
  | 0, 2 => 0xffffffff00000007fe003ff80ffe0f83f07e0c000000e00000ffe007ff001fc006018030060ffe00000ffffffffc1f03e07c
  | 0, 3 => 0x631ba0700c3c7fe6ebff9bf0f9ce45c8b93c000000000000fe739c3386700000000000000000000000000007ffffc1c03
  | 0, 4 => 0xff1ef7bef7dec007c1fe3fc7f0f1f37faff5ffff98c6e8dd1bf018c604c0983c00000e01c03f0f9ce7dcfb9c001806e0dc1b
  | 0, 5 => 0x3c7ffffcdd1b0f00000000003ffe318f31e63
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x333f07e8fd1ffffffffffffffaabffffffb1f7bbd6b51ea3d4667fffd8ffff444294ae15c2b5540000004e0bffd6b59eb3d6
  | 0, 1 => 0x889fffff02003c46b5af35e6b1f0e73ba774ee6600009c0002223f07c8f91f400294a614c29889fffff02001117fe043ff80
  | 0, 2 => 0xffffffffaef59557fe0c3ff82ddc0f83706e0a227ffffc0800bba007ef001fc88fc1f23e47d77600000fdffffffebfbff7ff
  | 0, 3 => 0x190e73ba570ad7d7feeebffbbe0f18c4588b13c442109212420ee529432865088fc1f23e47d110000200400a667ffffd5c2b
  | 0, 4 => 0xff1ef7bef7decccfd5fe3fc7f3f3f77faff5ffffffffffffffe010840480903c46b5af35e6bf1fbdefddfbbc4c394ee1dc3b
  | 0, 5 => 0x27e7ffffddd3b1f0421222444bffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 43 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 43 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 43 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 43 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 6 0) :: stateWiresD n (ids >>> 6)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 6 0) :: stateWiresS n (ids >>> 6)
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
  | 4 => 1
  | 5 => 16
  | 6 => 29
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x3b308931
  | 5, 0 => 0xd96531d9d03c611ccf3184eba11cd01c995d87ab9333cc0188757fdd8262d16c7f7f4a55767e311263cc0a6b5db1b63e5ac8d88c35bab075275976631f38cf0e
  | 6, 0 => 0xfb022fcef29f43afd5de26c6d36836eeb440a0ff988d611597d82d7077c76deb721a0e6b64bb3f045e051e6d59c88df7520e2b325204903b48dbbf7e47d0e34d31e1093f2e3c06b32616285c1fd30ae51f376cbd194e5196162dc95514e06d2411fce60d11eec1c610878fbf0bd32a630114de3f
  | 7, 0 => 0xdd5a9d66a6db65159eb586be91edaff86b3ea211407e18382ebb9d352cdfff61112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x80201004060080c01018020300402008140101802030040e0080c01018020500406008140101
  | 6, 0 => 0x180203004040001401018020200004000100001802010040c0001c01020000000004000080001802030040c0000800018020600004000080001082040000c000180002
  | 7, 0 => 0x20000c0001800010000600008000080001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_78 roots_78 5 s ws hint
  | 1 => checkCutEntry dom_118 roots_118 6 s ws hint
  | 2 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 3 => checkCutEntry dom_110 roots_110 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 19 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_78 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_118 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 28 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 28 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 50 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 50 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 19 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 19 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_126 goal_126 := by
    have h0 : isConstB dom_126 goal_126 = false := by decide +kernel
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

end S_126

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(6, 14), (6, 70), (7, 15), (7, 71), (8, 72), (9, 73), (10, 14), (10, 74), (11, 15), (11, 75), (12, 14), (12, 76), (13, 15), (13, 77), (16, 80), (17, 49), (17, 81), (18, 82), (19, 51), (19, 83), (20, 84), (21, 53), (21, 85), (22, 30), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 88), (25, 57), (25, 89), (26, 30), (26, 90), (27, 31), (27, 59), (27, 91), (28, 30), (28, 92), (29, 31), (29, 61), (29, 93), (32, 96), (33, 49), (33, 97), (34, 98), (35, 51), (35, 99), (36, 100), (37, 53), (37, 101), (38, 46), (38, 54), (38, 102), (39, 47), (39, 55), (39, 103), (40, 104), (41, 57), (41, 105), (42, 46), (42, 106), (43, 47), (43, 59), (43, 107), (44, 46), (44, 108), (45, 47), (45, 61), (45, 109), (48, 49), (48, 112), (50, 51), (50, 54), (50, 114), (52, 53), (52, 54), (52, 116), (56, 57), (56, 120), (58, 59), (58, 62), (58, 122), (60, 61), (60, 62), (60, 124), (64, 72), (64, 80), (64, 96), (65, 73), (65, 81), (65, 97), (66, 70), (66, 74), (66, 82), (66, 98), (67, 71), (67, 75), (67, 83), (67, 99), (68, 70), (68, 76), (68, 84), (68, 100), (69, 71), (69, 77), (69, 85), (69, 101)]
def r1sG : List Nat := [6, 6, 7, 7, 8, 9, 10, 10, 11, 11, 12, 12, 13, 13, 16, 17, 17, 18, 19, 19, 20, 21, 21, 22, 22, 22, 23, 23, 23, 24, 25, 25, 26, 26, 27, 27, 27, 28, 28, 29, 29, 29, 32, 33, 33, 34, 35, 35, 36, 37, 37, 38, 38, 38, 39, 39, 39, 40, 41, 41, 42, 42, 43, 43, 43, 44, 44, 45, 45, 45, 48, 48, 50, 50, 50, 52, 52, 52, 56, 56, 58, 58, 58, 60, 60, 60, 64, 64, 64, 65, 65, 65, 66, 66, 66, 66, 67, 67, 67, 67, 68, 68, 68, 68, 69, 69, 69, 69]
def r2sG : List Nat := [14, 70, 15, 71, 72, 73, 14, 74, 15, 75, 14, 76, 15, 77, 80, 49, 81, 82, 51, 83, 84, 53, 85, 30, 54, 86, 31, 55, 87, 88, 57, 89, 30, 90, 31, 59, 91, 30, 92, 31, 61, 93, 96, 49, 97, 98, 51, 99, 100, 53, 101, 46, 54, 102, 47, 55, 103, 104, 57, 105, 46, 106, 47, 59, 107, 46, 108, 47, 61, 109, 49, 112, 51, 54, 114, 53, 54, 116, 57, 120, 59, 62, 122, 61, 62, 124, 72, 80, 96, 73, 81, 97, 70, 74, 82, 98, 71, 75, 83, 99, 70, 76, 84, 100, 71, 77, 85, 101]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [73852617908297, 66069971668534, 73766517229638, 73766720856146, 73917111814224, 24448116148494, 73835173261664, 42980868182321, 63939902770742, 73783633645131, 63871587344438, 75965574041670, 73835505141830, 49603707818545, 31985784079886, 63940306817078, 24438817894710, 73835172221024, 73714911563848, 42980868116494, 73852418869345, 42980868116534, 63871183294006, 29786726877198, 73766722220368, 25388528318024, 63939634335286]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 23
  | 6 => 232
  | 7 => 411
  | 8 => 205
  | 9 => 23
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2266690d
  | 5, 0 => 0xeee8af33e38be944c7181accadaf8bffa41132598e6301488bca6a8d865c5eb18382c198829fc9a671a746f26bd337d257f47af550e41a094d18d31840427edb3e2133b32d426c351f4b71d4152313e411bdf2da10df9220073765ee
  | 6, 0 => 0x24a4c1d0246a18cb23ef5b1723c9d5bf23362b1c22a1173222090bdf20a098fa208b90a520628975200f6cc11f9c71af1e88833c1e5ad6b41def41511d9b0ab11c12fff31b51be261b3f77e41b06e11a1a7657801a50f1a11a01514419cd735619053b1818881736185be6de172231bc17138d7f158249c5153ece51149c48a8141d53e51311cdc912cba5c81237916d1216417f12136916119699f410e1ba7910a2d26f10a1b6980dd197c50d76ad5e0d7533d90d4922430b2e85c80adc978c0a46f5300a3ea3730a27a06408a255e9080498e8075d413505ee2e1d055ecc9e0529c3e80507584f04d87ddf046be3f5044a92f2042d87860376330c00b33213
  | 6, 1 => 0x610c1e056085ea936019d0ad5f0bb7a85d7860635c3e11265b2e80225a4e7c30596bf7fd57e17d1e57217c8c571d93d755d15c575538ebcd552cae2d537727b9531f0c56525c086d52465cb3522c144a4f9dcb624f5d90f14e9bebe44e8fc1784e22f3fd4cfbc91b4cb4f4d54b1fa8104b13da0d4a219f0049a0523f48fd36db47648675474101a446a892044582e16845716d424568e5084453de4e43b8cf59422506ca3b11401339d9b9823701c37136bcb52b3664588d35d507db33b0ae613390442631d89b0d31192c6130aafe27303368642fabd2282eaa156f2c2646882bb89f5e2a4e5a9728acfc9628494213281e6ea6275d6198272c04c226686d89
  | 6, 2 => 0xa7b663c4a57ca65da5617125a01f20ab9abe2c469a50e8ce99c9331b977ab6df9745383393ea2c3c924e2e8a91bdb93f8ff4ff188f330dea8e617dd98e16a2cf8be04bf489dd6c9a8463506f83cf581783ca0258832e327e81b722bb80f526ef808f337e7ed3c18e7c6c56c77b61d1517af413137aa857d97997c3d87933493378767d21782baefe76fe32ba76d1b91f76af3afa75c2f7b67557b1d474dcc3b47462bdc5709b676e70905f1a6ff25b746e85e0e16df8a2596da718386d63e8576d14df8c6cd3d4356c2d10ed6c1e55c36bd5c2f46bc4843e6ba64bea6ab2365d680bf7cd6793f0db6770c68766a6bbad62d07e1d62b0e20761c0d12c616f1475
  | 6, 3 => 0xff0d89cdfed6ad8ef9590098ee67ec6ced1041a5e989ac1ee3680e58e2959126d66fc88fd5373952d473950bd1510d0dd14acd87d1281b84cdfbf673cc0c986bcbe3cd4acb8cfb19cb6b8f3dcb4b3ea0ca68fe4ec889e1fdc670cd5dc5b01e35c2eec192c2d713f0c1587c75bf7ae39dbe492089bba16874bb483c8ab7c79a09b72f0b5fb64c700ab531571ab4e74e5fb1c02771af8ece35aeed3581ad21cf23
  | 7, 0 => 0x142c76a414017f8f13feeb2a13608136132f3bae131ee007130fd18112ba531e1285f65712373fbc115f3c3310d0e74110820ec21081e15510048b0e0f85b2230f19f7db0f105e6c0e5af6700e3a65150e150fb00d7533d90d1b929a0cec5b6b0cb169890c16bb390c03a0e80b803e6e0b6c7e5f0b41e2b90b1b5e390af09fa90a8a9ccb0a76054e0a607e3f0a35e04f0a066b880983222b098320f8094124f808c5f60d089a90f10822505407f0e6be06f48d4d06e6a5af067b9ace067954720603969505b0d54a0585680904e907d704cf7e76044a92f204254280037b898703037fac02f3ef2a02b507200281d7f901db18260135dd5800fcbcf600858b70
  | 7, 1 => 0x2d054bb12cbb47192c7fb95e2bacdc4f2ab8bc422a8da6f62a23f4e029e3487529118cb728c575b72889dfb827d76dbf26e607dc26e51bb626b72d6c26a278e6267e83c9265d765726477c6f2604191425bca7b22525f79c252081eb24f0264b24c8d88023daaaca2378220f2147954021329617208e22141fe02fab1fdc97541f78eff01f4b33be1edcc3e71eacccd81e58efb41de063d01dc42c041dba7acf1d60c67e1d07a1f51cfaceec1cd04f981ccb26ab1c9206cb1c3f7be31bb123a61b9ca5701b61e0a31ab409c31a523d9b191b9f8b18da53f6187aa23a1865826518557389181f5a64173fb09717352f2d1676607f157a293414918ffc14865304
  | 7, 2 => 0x49fd1e33493c112548ce6b2848471d1647c39e7f472c79c2463248ef45a8854c44c160224455152e43c549dd4361dbbd4314f16b42d043244286ca78426a40324234e4024208802a42022b1641ee1c4e411cb88c4109846a4105f897407773e1406732c93ffbddef3fc90f903f8fbd6e3f2025833effef4a3df1af803d5e20cf3d306db33cf964d43c6814003c4b10423c32099e3b0f6b8c3a7fb8a33a2def253a14a5ed38dddf433760f952370d305a36d13d0836c2c610367181b035d2f73e34dd655d343c5d9032c06a06328181fc32806625323c2d9e30ea05063096061d2fa77c282ea2529b2e3c25af2e1cd4c82df9b0962d46e0c92d1a2a272d0d3555
  | 7, 3 => 0x66a7785d665fd2a1659f6b4764ac46a9649f712d63f0f932636865346350953a6339c449631f81fe62b585de6243099e619ad6006170c8d660ad5f7f606a4bdc5fb94ce95f57bf115d4a518f5d0817725c64ed535c34b5515bc1c96e5ae6aba75a9addfb5a8ca0695a1e2c7e598ae4f75970d25d58b2af445870558a5843081a5800bbc457d02a7457b3b768576d74ab574a8539563d0efb561e5e5755cb0662558290ff54c5c3a154ac18085473a4ae54555a7553efa08053b74a9a536839ed52c6d64b51f7a4b851bc0ac0518a81b55111d4fe4dab52544d974eeb4cefeac44cafc42b4c2d0a244bfae40b4b7e2cae4b4903c74adc1d9f4ac707e74a8bac23
  | 7, 4 => 0x8a62643c89ca895c8972a06889517772891a43d688856b3a8776b7a786be1089869e57aa84ee424084a6e25584a63bd9849ccb7e848f9194834dc4028282057182649a2080ea673580b0623380a9c5467f570ff07f01ab137e9f1d377e1cc0b37d16a8c67d0d2faf7ce6e5067b7ba71e78c3b6787814a3f477778c9c7774d090753cc96d7441ccab7310fd59728acbbf7210a19d713c407e711c20a1708c04e0708aaf14706e7105705255ab7001a38a6f150a236e93a4626e2499f26dd6e7906d95c58e6d25898b6d1343496cfe579d6cf2899a6cae73386c73003d6b68de716ac576e76ab2365d6a1afc926889798768825ff867c625f167501ccf67479495
  | 7, 5 => 0xc1fcbc5cc1efb43bc19019f2c00af1d9bfbba9efbf7ae39dbdd48811bd0be843bcafb1cdbba7e2a8bb9015cab9dfc332b94491ecb72f0b5fb6e050f2b535b349b46daebcb29e94c3b26574e3b111bd77aff5525caf9a92deadbefb81ad9f50ddab3fc362a9b54883a978411ba931d88ea7853533a76b2299a641fffca544d575a4375f37a41a2818a2e4f9b6a1758bf8a0cb1b1e9e4b06549e4081b29cc13bae9c1a348e9b7673659b0cbe509ae80bd39ad102409ac8bd3a9a552cae9a0a5e8b9756accd9736616197261b43971b8fdd96bb734196416d52945db72e926f0ea791bbe7fb914a97e39113a2ba90e847ba9064906e8fdb090f8fd751e68da333cb
  | 7, 6 => 0xfef59a88f4b06a34ef5629feed4a3ecae84f7ceae727c1fbe71e53e4e4b5c37de18ca190e0e785a4dfb63837dbbe72bfdaf75908d8ed311ad82b1f97d71006a7d68b9750d498a7e6d30220a3d2ee8afccf007eb0cd679067cd1e72efc78ad4a6c56630fac364ebf7c30fa331
  | 8, 0 => 0x2e8161812de250752dc2dfc42d9c2f0a2d5eedfb2cfa0dc62c54b4db2bacdc4f2b61d08529cf964b285f62b527b71d74278bc27426c7b764268b7a772617efd52603f20d25050bbd24582c84237cdf7522240434214a3b7420e98c7920d44a152073dbac1da928251d41d2641cf51ab41c92f1f71a69146e19056fde168f19c11634e8be15ecdf7b1526407d13e03d4013b0aa6913741cbf12c8e87512afea6012034bf4116a6fd51134d98b10cf47f710bf0189100673930edfb3a80ea43b7c0dadfa5a0d1b929a0bfe0a83099e478e08b41c57072f7f9a0703f3cf0650719204e2615e04394048039fa6b50351edf202c61e3b020b074f01701e9d009aa86a
  | 8, 1 => 0x6aef6af06aad1ab569f325c9698745fb6810f87c66a00faf6633c4bb65a3f96a650d0185640b0b2163e72fb762fb68196256236e61da8d7c61c4ca09616e6cfb60de9ed75ed814615e76f40d5e46c38d5e10b92b5c5e68305c09abb45abc8ed05a0866b158afec95582b812f56bc14ea561e5e5753ad0ab152f4ce4050833dec4fd860234ef8d9b44c976bcf4b9d19a848812873485d335648262bfc479b573f44a1f91243ce3f71431145a4416b83fa4157e954404bf1993fa2db913ee651823ea9d6383e70b6583d4090303ab9038338b598033758d8c1360b263135d77e8e34ee810e3464a5e43415ef49333debc0326090e230f8a76830ef0df92ecb0af8
  | 8, 2 => 0xc963e4c0c949d226c6160ec4c4c3a943bceb6dddbceaf729b680120eb63c66bbb36ea165b3294770b30751c1b1b9b89cac4113c9aba938e9ab5eb05caaf8f363a9dcb0daa87d0737a6ccf1cda1198008a0a9e64299f3538199563c299953801d971b78fa96207c389599154294a40e8993ef512a925f47ca90f3b9b08f0439188e51afca8ca426748bf9ac1f8bf8ef468ab1aaa888a5086d8494356b8379858d834f786382bdd06b7eb1fcf27e439ce07b6994847b4f81ea7ae5581c7a915ed17a4f05177a4a86af781bbe8877a9b5ef7761408c7546e97a7432ac4a73784e8e7349f8067261ed797080983d701382ee6f8e46346ece9a516e65d2306ca5b774
  | 8, 3 => 0xf9590098ef463ff4ededfff3e5439b84e4ee52bee3db6be9e1e9a166e19a597cdeea97d0d64c5e49d30b8ebacf7e006acb10881b
  | 9, 0 => 0xfbb07c3ff4ea3e47d54d50f2cd3d5fe9c2f82f95b777c4cfac905a35904481bd85e9baae7be7163e5b7212f34d8b8bdc42022b163f2081f12a92cbe4227957f71b37b02519d93785120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff15151515ffffffffc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ff00ff00ff00ff00c000c000c000c000ffffffffffffffff0000000000000000ffff0000ffff0000ffff0000ffff0000ffc0ffc0ffc0ffc0ff00ff00ff00ff00ffffffff00000000eaeaeaea00000000ffffffffffffffffc0c0c0c0c0c0c0c0
  | 0, 1 => 0xffffffffffffffffff00ff00ff00ff00ffffffc0ffffffc0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff00000000ffff0000ffff0000000000000000ffffffffffffffffffffffff00000000ffffffff00000000ffff0000ffff0000eaea0000eaea0000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0x3f3f3f3f3f3f3f3fffffffffc0c0c0c0ffffffffc0c0c0c0ffffffffffffffffffff000000000000ffffffffffffffffffffffff00000000ffffffffffff0000ffff0000ffff0000ffffffffffffffffaaaaaaaaaaaaaaaa0000ffff0000ffff0000ffff0000ffffffffffffffffffffeaeaeaeaeaeaeaea
  | 0, 3 => 0xff00ff00ff00ff00ff00ff00ff00ffc0c0c0c0c0c0c0c03f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fffff000000000000ffff000000000000ffffffffffff0000ffffffffffff0000ffffffc0ffffffc0ff00ff00ff00ff00c0c0c0c0c0c0c0c00000000000000000ff00ff00ff00ff00ea00ea00ea00ea00
  | 0, 4 => 0xf0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0ffffff00ffffff00ffffff00ffffff00ffffffffffff0000ffffffff00000000ffffffffffffffffffff0000ffff0000ff3fff00ff3fff00ff3fff00ff3fff0015151515151515155555555555555555eaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaac0c03f3fc0c03f3fc0c03f3fc0c03f3f
  | 0, 5 => 0x3f3f3f3f3f3f3f3f2a2a2a2a2a2a2a2aeaeaeaea00000000eaeaeaea00000000ffffffffffc0ffc0c0c0c0c0c0c0c0c0ffffffff0000000000000000000000000000000000000000555555555555555500000000ffffffff00000000ffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffc0c0ffffc0c0ffff0000ffff0000
  | 0, 6 => 0xfffffffffafafafaaaaaaaaaaaaaaaaaffffffff00000000aaaaaaaa00000000ffffffffc0c0c0c0c0c0c0c0c0c0c0c0eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffc0c0ffffc0c0ffffc0c0ffffc0c0eaea0000eaea0000eaea0000eaea0000ffffffff00000000ffffaaaa00000000ffffffffff00ff00ffffffffff00ff00
  | 0, 7 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccc0c00000c0c00000c0c00000c0c00000ffffff00ff00ff00ffffff00ff00ff0015151515151515151515151515151515ffffffff00000000ffff000000000000fafa0000fafa0000aaaa0000aaaa0000
  | 0, 8 => 0xaaaaaaaaffffffffaaaaaaaaffffffff0000000000000000eaeaeaeaeaeaeaeaffff0000ffff0000ffff000000000000ffffc0c0ffffc0c0c0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0c0c0c0c0c0c0c0c0ffffff00ffffff00ff00ff00ff00ff0000000000ffffffff00000000ffff0000ff0fff00ff0fff00ff0fff00ff0fff00
  | 0, 9 => 0xffff0000ffff0000aaaa0000aaaa0000ffff0000ffff0000ffff0000f0f000000000000000ff00ff00ff00ff00ff00ffffffffffffffff00ffffffffffffff00ffff0000ffff0000eeee0000eeee0000aaaaeaeaaaaaeaeaaaaaeaeaaaaaeaea000000ff00ff00ff000000ff00ff00ffff00ff00ff00ff00cc00cc00cc00cc00
  | 0, 10 => 0xffffffffffffffffc0c0c0c000000000ffffffffeaeaeaeaaaaaaaaaaaaaaaaac0c0c0c000000000c0c0c0c000000000fafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffc0c0ffffffffffffc0c0aaaaafafaaaaafafaaaaafafaaaaafafeaeaeaeaeaeaeaeaeaea0000eaea0000ffff0000ffff0000ffff0000c0c00000
  | 0, 11 => 0xfffffffff0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffff0000ffff0000ffff0000ff000000ffffc0c0ffffc0c0aaaa8080aaaa8080ffffffffffffffff1515151515151515eaea0000eaea0000aaaa0000aaaa000015150000151500001515000015150000ffffffffffaaffaaaaaaaaaaaaaaaaaa
  | 0, 12 => 0xffffffff0000c0c0ffffffff0000c0c0aaaaaaaaaaaaaaaaeaeaeaeaeaeaeaeaaaaaaaffaaaaaaffaaaaaaffaaaaaaff11111111111111115555555555555555ffffffffffffff00ffffffff00000000c0c0c0c0ffffffff00000000ffffffffaaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee
  | 0, 13 => 0xffff0000ffff0000000000003f3f3f3f000000003f3f3f3fffffffffff00ff00ff00ff00ff00ff00ffffffffff00ff000000000000000000ff00ff00ff00ff00ff33ff33ff33ff33ffffff00ffffff000000000000000000c0c0c0c0c0c0c0c0ffffffffffffffff0000000000000000c0c0c0c0c0c0c0c0
  | 0, 14 => 0xffffffff00000000ff00ff0000000000ffffaaaaffffaaaaeaeaaaaaeaeaaaaa000000003f3f3f3f00000000ffffffffffffffffffffffffeaeaeaeaaaaaaaaaffffccccffffccccaaaa8888aaaa8888ffffffffffffc0c0ffffffff00000000ffffffffffffffffffffffffaaaaaaaaffff0000ffff0000ffffffffffffffff
  | 0, 15 => 0xffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ff00ff00fa00fa00fa00fa00aaaaffffaaaaffffaaaaaaaaaaaaaaaa0000000000000000555555550000000000003f3f00003f3f3f3f3f3f3f3f3f3fffff0000ffff0000ffff0000ffffffffffffffffff00ff00aaaaaaaaaa00aa00ffffffffc0c0c0c00000000000000000
  | 1, 0 => 0xffffffffc0c0c0c0eaeaeaeac0c0c0c0afafafafafafafafaaaaaaaaaaaaaaaaffffc0c0ffffc0c00000000000000000c0c0c0c0c0c0c0c0d5d5d5d5d5d5d5d5ffffffffffffffffeaea0000eaea0000ffff0000ffff0000c0c00000c0c00000ffffffffeaeaeaeaeaeaeaeaeaeaeaeaffffc0c0c0c0c0c0ffffc0c0c0c0c0c0
  | 1, 1 => 0xbfbfbfbfbfbfbfbfaaaaaaaaaaaaaaaa00ff00ff00ff00ff00cc00cc00cc00cccccccccccccccccc3333333333333333ffffffffc0c0c0c0ffffffff0000000000ff00ff00ff00ff00c000c000c000c0aaaaaaaabfbfbfbfaaaaaaaabfbfbfbfeaeaaaaaeaeaaaaaeaeaaaaaeaeaaaaa00000000000000001515151515151515
  | 1, 2 => 0xf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f333333333333333333333333333333333fffffffffffffffff0f0f0f0f0f0f0f0ff00ff00ff00ff00ff3fff3fff3fff3fffffffffeaeaeaeaffffffffeaeaeaeaeaeaeaeaeaeaeaea0000000000000000c0c0c0c0c0c0c0c08080808080808080eaeaea00eaeaea00eaeaea00eaeaea00
  | 1, 3 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0aaaaffffaaaaffffaaaaffffaaaafffffffffafafffffafaaaaaaaaaaaaaaaaa0000000000000000ffffffff00000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0cfcfcfcfcccccccccfcfcfcfcccccccc0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff00f000f000f000f000
  | 1, 4 => 0xffffffff00000000ffffffffffffffffffffffffffffffffffaaffaaffaaffaa00000000333333330000000033333333ccccccccc0c0c0c0ccccccccc0c0c0c0aaaaaaaaafafafafaaaaaaaaafafafafffffccccccccccccffffccccccccccccffffccccffffccccccccccccccccccccffffffff00000000ffffffff0000ffff
  | 1, 5 => 0xfffffffff0f0f0f00000000000000000ffff0000ffff00000000000000000000ffffffaaffffffaaaaaaaaaaaaaaaaaaffffccccffffccccffffccccffffccccffffffffccccccccffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffccccccccccccccccffffffffccccccccffffffffcccccccc
  | 1, 6 => 0xf3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0ffffccccffffcccc0000000000000000ffffffffffffffffffc0ffc0ffc0ffc000000000000000000f0f0f0f0f0f0f0ff0f0f0f0f0f0f0f000000000000000000000000000000000f0f0f0f0f0f0f0f0ff00ff00ff00ff00ee00ee00ee00ee00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc
  | 1, 7 => 0xfffffffffff0fff0f0f0f0f0f0f0f0f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaac0c0c0c0c0c0c0c0ccccccccccccccccffff0000ffff0000f0f00000f0f00000ffff0000ffff0000ff000000ff000000fffffffffff0fff0fffffffffff0fff0
  | 1, 8 => 0xcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffffffffffffffffffffffffff00ff00fffff0f0fffff0f0fffff0f0fffff0f00000f0f00000f0f00000f0f00000f0f033333030333330303333303033333030f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ff00ff00ff00ff00fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff
  | 1, 9 => 0xccccc0c0ccccc0c0c0c0c0c0c0c0c0c0ffffffffffffccccffffffffffffccccff33ff00ff33ff00ff33ff00ff33ff00ccccccccccccccccc0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c033333333333333333030303030303030ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0fffffffffffffffffffffffff0f0f0f0
  | 1, 10 => 0xff000000ff000000ff000000ff00000000ffffffff0000000000000000ffffffffffffffffffffffffc0c0c0c030303030303030303030303030303030bbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa000000000f0f0f0f0f0f0f0f0f0f0f0fcccccccc00000000cccccccc00000000cccc0000cccc0000cccc0000cccc0000
  | 1, 11 => 0xfff0fff0fff0fff0fff0fff0fff0fff0ccccccccccccccccffffffffffffffffccccc0c0ccccc0c0ccccc0c0ccccc0c033333333333333330000000000000000ffffffffffffffffcccc0000cccc000000003333000033330000333300003333fffffcfcfffffcfcfffffcfcfffffcfccccccfcfcccccfcfcccccfcfcccccfcf
  | 1, 12 => 0x3f3f00003f3f00003f3f00003f3f00000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00000000c0c0c0c000000000c0c0c0c0cccccccccccccccc8888888888888888fffffffffffffffffcfcfcfcfcfcfcfc00000000000000003333333333333333cccccccccccccccc0000000000000000ffffffffcccccccccccccccccccccccc
  | 1, 13 => 0xffeaffeaffeaffeaffeaffeaffeaffeafffff0f0fffff0f0f0f0f0f0f0f0f0f0000000000000000000ff00ff00ff00fff0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0ffffffffffffffffffccffccffccffccffffffff00000000c0c0c0c000000000ffffffc0ffffffc0ffffffc0ffffffc0
  | 1, 14 => 0xffff0000ffffffccffccffccffccffccffccffccffccffffffffffffffffcccccccc00000000f0f00000f0f00000f0f00000f0f000003f3f3f3f3f3f3f3f0000000000000000ffffffffffffffffeeeeeeeeeeeeeeee0f0f00000f0f00000f0f00000f0f0000ffffffffffffffffffffffffffff0000
  | 1, 15 => 0xf0f0f0f0f0f0f0f000000000000000033330000333300003333000033330000ffffffccffffffccffffffccffffffcc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x30201004
  | 5, 0, 0 => 0x1b1c06050d046001b150806125000a02000d115000a031a000d500030801001950003011806045000a03020d17516031508000d600141308061250008010611045000a030210005000a030f0e0d5000a08060d0c5000b0a080906500030806070450003010605045
  | 5, 0, 1 => 0xa08200d045000301061f045000a03080d1e50008010906045000308011d0451b150800060d6000a030200125
  | 6, 0, 0 => 0xa031a060d046000a0308062f046000b0a03082e066000a03082d0d046001403060d1f2c6000308062b2a046000a0308291d046000a2808000d046000b0a0308270d60a261508060d04700252408060d046000a0323060d046000a080d1d11046000b0a030810066000a03080622046000b0a030806216
  | 6, 0, 1 => 0x333908060d046000b0a030d1d1f6000a08341d110460a030f082e06047000a03080638046000a03100605046000a03080637046000b0a08061211600060d1f112a046003003080636046000b0a0308350d6000b0a0334061f6000a0308121d046000a330832060460031030806120460030261c060d046
  | 6, 0, 2 => 0x339060d1f046000a08063f11046000a02060d11046002524083e3d126000a33083c1204630162603060d047000a3b033406046000306121f2a046000a0308361d046000a03230d1d0460a031c06050d0470a331c08000d047000a08090612046000a03150806126000a0332061f046000b0a0308063a6
  | 6, 0, 3 => 0xb0a030846066000a0302061204600140308350d046000a45080612046001b1c080d1d046000b0a0306050d6000a03084412046000a03084312046000b0a0342060d60a03150800060d7000a13060d1f046000a3b030d1d046000308060d41046000a03081d2f046000a0340060d046001b1c083406046
  | 6, 0, 4 => 0xa03080652046000b033908060d6000a03085106046000a5008060d0460003083e0106046000a03064f1f0460a450800060d047000a4e08060d046000a03060d4d046004c1c08060d046000a084b0612046000a08064a11046000a03060d49046000b0a0348060d6000308471d2a046000b08060d112a6
  | 6, 0, 5 => 0xa0308065c046000a0308065b046000a0308065a046000a08062111046000b0a0308064f6000a0306291f046000b0a2808060d6000a03080659046000a0308065804600160308570d046000a03080656046000a083e3d0d0c6000b160308550d6000b0a030806546000b0a1308060d600531c08060d046
  | 6, 0, 6 => 0x6708060d11046000b0a030866066000a34061f11046000308010006046002503083406046000a03080665046000a03082b1d046000a0308066404600630308060d046000308060d62046000a0308066104600030806602a046000308060d5f2c60003085e3d0d046000a5d08060d046000a08100611046
  | 6, 0, 7 => 0xa03121d1f04600700a6f08060d6000308550d6e0460014036d060d046000a030f060d6c6000a036b060d046000b0a030806296000a0308471d046000a08063a11046000a0d1d1f11046000a3b33060d046000a03080106046000308340106046002503080d1d046000a2408060d6a600690a0308680d6
  | 6, 0, 8 => 0x300377060d0460a331508060d047000a48060d11046000a03087606046000308060d750460014030806122c6000a03087406046000a0308440d046000b0a083406116000a03080673046000a06050d11046000306471f2a046000a03101806046001b1c060d1f04600720308060d046007103080636046
  | 6, 0, 9 => 0xb1b1c08060d600304508060d046000a0308067c046000b0a0308121d6000a03081000196000a03080d7b046000a03480612046000b0a3b03060d600080612112a046000a030605120460a261c0f060d047000a7a08060d046000a03420612046000a03080679046000b0a080d1d116000a0308000d786
  | 6, 0, 10 => 0xa03080686046000a2408060d856001403080636046000a13080612046000a03088406046000a03088306046000a3308820d046000a03088106046000a45080d1d046000a80030834046000b030806472a6000a037f0f000d6000a45083406046000a037e0612046000a08067d11046000a03083444046
  | 6, 0, 11 => 0x8c08060d11046000a26083206046001b15083e3d126000308100106046000a03060d8b046000a03080d17196000a0306471f046000a0302000d046000a0308068a046000b0a030889066000a28080612046000a03080688046000003080106045001b1508060d046000a03088706046000a03062b1f046
  | 6, 0, 12 => 0x14030834062c6000a3b030612046000a03180612046000b0a03080d1d6000a03440d1f046000a08121d11046000a03084606046000a0308068f046000a0342060d046000b0a0306121f6000a03060d8e046000a03082e1d046000a03083e0d8d6000b0a030806476000a0308101d046000b0a060d1f116
  | 6, 0, 13 => 0xb0a0302060d6000a0308001219600000a0302000d51b1c0800060d0471b0a0306050d04700080d1d112a046000b0a0308341d6000a08000d11196000a03088f1d04600083406112a046000a0308067d046000a03420d1d046000a03089006046001403080d1d2c6001b1c080612046000a03423406046
  | 6, 0, 14 => 0xa0394060d046000a03063a1f046000a03080612046000a0310061f046009303082e06046000a03081006926000a03088135046000a03081091046
  | 7, 0, 0 => 0xa0308060d04787000b0a03083e3d9e7000a03083e3d9d04700000a03080636046000a03083d2b9904700000a080d1d11046000b0a9c0308060d7000b0a03083d9b0d7000a03089a0d99047000b0a03083e0612700033e060d1f2a047000a030844060d04700033e983d0d2a047000a08970d9611047000a0308950d1d04700300a030f060d047
  | 7, 0, 1 => 0xa083e3d2b11047000b0a031c08060d7000a0308971296047000a080d969911047000b0a030806550d7000a030810061204700700b0a0308060d7000a0308060da5047000a030895a40d047000a03083e3da3047000a800308060d047000aa20308060d047000a0308a1060d04700a003083e3d0d047000a03083406042c7000b0a03089f3d0d7
  | 7, 0, 2 => 0x1b1c08060d04600ab0a0308060d047000a030806570d047000b0a0308aa3d0d7000a3d0d991f1104700000a0308121d046000a0308a9060d047000ba80a0308060d7000a45083e060d047000a03080d1d042c700a70a0308060d04700000a3b03060d046002503083d0d99047000a03083d0629047000a03a6080612047000a03083e440d047
  | 7, 0, 3 => 0xb0a0308b2060d7000a037f0f060d047000a033eb13d12047000a0308129699047001403083e3d0d6c700000a0398060d0460000030806472a046000a03083400060470a031c0f08060d048000a08b0060d11047001b0a03080612047000a0308953d0daf7000a03083d4799047000a03060d1f04ae7000a03083e3dad047000aac03060d1f047
  | 7, 0, 4 => 0xa030834a906047000a0308b00612047000a03083e069e047002503083e3d12047000a083e129611047000a0308060d04b67000b03083e060d2a7000b0a033d060d1f7000a0308000d1d047000a08343d0611047000a033d12991f047000a2603083406047000a03b508060d047000a0308060db4047000308060d2a04b37000b0a0308060d967
  | 7, 0, 5 => 0xa0308b9060d047000a0308060d5f04700b80a0308060d047000a3308060d11047000a03083d063604700000a0308000d196001b0a2408060d047000a083d0d1d110470000030834062a04600710a03080612047000a3e3d121f11047000a2603080d1d047000b0a030f08060d7000b0a08060d110471b0a030800060d048000a0308b73d0d047
  | 7, 0, 6 => 0xc10a0308060d04700c00a0308b23d0d7000b0a0308060dae7001403083e0d962c7000b0a03080612047000a0308bf3d0d04700be0308bd3d12047000a3b033d060d04700000a030806bc046000b0a083d0d99117000b0a03083ebb0d700160a03060d1f047000a031508060d047000a083e343d11047000a0308ba060d047000b0a0308060d197
  | 7, 0, 7 => 0xb0a03083d129970030261c3e3d0d0470003083d06472a047000ac50308060d047000a08060d11c404700000a03088906046000a03083e0dc30470014033e3d0d1f2c7000a08c23d0d11047000a03423e0d96047001b1c083d060d047000a33030806120470a2615083e3d0d048000a03083d121d047002524083e3d0d047000a03060d1f11047
  | 7, 0, 8 => 0xa0308060d046c7000a332408060d047000b0a083e3d12117003e3d0d1f112a047003003083e3d36047000a0308c23d12047000a083ecc0d11047000a08cb3d0d11047000a03083e0dca04700083e0d96112a047000a0308a1430d047000a030895c90d04700c80a0308060d047000a083ec70d1104700c60a0308060d047003103083e3d12047
  | 7, 0, 9 => 0xa083e3d3f11047000a034208060d047000b0a0308060d11700690b0a0308060d7000a2403060d1f047000a03083e100604700000a0308062b046000ac503083406047000a03083ecc12047000a08060d9911047000a0315083e3d127000b160a0308060d700140a08060d11047000a45083d0d99047000a03083ec712047000a03cd3e0d96047
  | 7, 0, 10 => 0xa03083d0dd2047000a030806129904700000a0308060d046000a133e3d0d1f0470000250308060d046000a03083e2e06047000b0a0308d1060d7000a0395060d1f0470003083e3d0d4104700140a03080612047000ac503080d1d047000a0308d0061204700000a0308cf0d04600ce0a0308060d0470003393e3d0d1f04700330308060d2a047
  | 7, 0, 11 => 0xa033e3d0d49047000b0a033e3d480d7000ad90308060d047000b083e3d0d112a7000a083e061211047000a03083ed80d04700000a03080647046000a45083e3d12047000a0308060dd7047000308060d2a04d6700000a060d1f11046300a330308060d04800d50a0308060d047000a083e0dd411047000a03083ed396047000b0a03423e3d0d7
  | 7, 0, 12 => 0xa037f08000d047000b0a240308060d700a80a08060d11047000a033e3d4f1f047000a0308db060d047000a03083e4f96047000a033e3d0d4d04700000a0306121f046000a083ed00dda047004c1c083e3d0d047000a03083e12d4047000a03083e063a047000a089f3d0d11047140a030800060d048000a030806124f047000a083e4b3d12047
  | 7, 0, 13 => 0xa0308065512047000a0300060d1f047000b0a13083e3d0d7000a03423e060d047000b0a0308060d1d7000b0a030895060d700000a03080d1d04600300a2603060d04700140308060d2a047000b0a03083edd0d7001403083e060d2c7000a03089f3d12047000a263308060d047000a03083d062b047000b0339083e3d0d7000a0308060d04dc7
  | 7, 0, 14 => 0xb0a03083e0d1d7000a08953d0d11b3700083e060d112a047000a0308100006047000a0308e3060d047000a0308aa3d12047000a03083e0de2e1700a80a03080612047000a033ee00d1f047002503083d060d047000b0a03083e3406700000b0a08060d116000b0a03df08060d700de0b0a0308060d7000a031c080612047000b0a03083e3d547
  | 7, 0, 15 => 0xa0308342e06047000a033d06121f0470016031c08060d047000a08060d110419700000a0308341d04600930a03083406047000a03083e29960470a031c0800060d048000308060d2ae504700000a33083c0d04600000b0a030806126000a0308340604927000a0f08060d11047000a03080612e4047000a0308103406047000a0308060d6e047
  | 7, 1, 0 => 0xb0a030800060d700000a0308063f04600000a0302060d0460003083e3d602a0470003083e3d0d5f2c7000b0a0308973d0d700000a4508060d046000a0308b70d96047000a030f08061204700000a0308440d046000aac08060d11047001b0a03083406047000a0308953d12b37000b0a03083d0de67000b0a03083e3d4f7000a033e3d291f047
  | 7, 1, 1 => 0x4c0a0308060d047000a0308061204ae7000a030806e90d047000ae80308060d047000b0a260308060d7000a03083e3d65047000a030834063a047000b0a033e0d961f7000a0308060de7047000a03083e3d6404700be0a0308cc0d047006303083e3d0d0470024033908060d047000a03083e3d61047001b0a03080d1d047000a0308061204197
  | 7, 1, 2 => 0x700a6f083e3d0d70014036d3e3d0d047001b1c083e0d96047000a0308060d17047000a030f3e3d0d6c7000a330308340604700530a0308060d047000a036b3e3d0d047000a3b033e0d96047000b0a03083e3d297000b0a03083406047000a030006050d047000a0308eb3d12047000a03ea08060d047000a0308060d04d6700140308060d042c7
  | 7, 1, 3 => 0xa0308061211047000a0308060ded047000a03083e3d73047000a0308ec3d0d047000a03a948060d04700033e3d471f2a0470a031c7f08060d048000b0a030806680d7000b0a0308060de17000a261c08060d047000a03080d1de70470003083e47962a047000a3303080d1d047001b1c3e3d0d1f047007103083e3d36047000b0a03080d1d047
  | 7, 1, 4 => 0xa03080621046000a033e3d481204700140a03083406047000a0308ee0d96047000b0a3b033e3d0d700083e3d12112a0470030140308060d0470a261c0f3e3d0d048000b0a037f08060d7000a3b0308060d047000b0aac083ed00d7000b0a0308c70d997000a03423e3d1204700c10b0a0308060d7000a03083e3d79047001403083e3d122c7
  | 7, 1, 5 => 0xa030895061204700000a0334061f04600f00a0308060d047000a03ef08340604700000a03082e06046000b03083e3d472a7000adf08060d1104700140a03080d1d047000a08060d1d11047000a083e3d7d11047000a0895060d11047000a330308000d04700000a03081006046000a9c0308060d047000b1b1c083e3d0d7003045083e3d0d047
  | 7, 1, 6 => 0x140308060d2c6000a030f0800060d7000a0800060d11047001b15083e3d0d047000a033e3d2b1f047000a031c083406047000a03083e3d86047001b0a03060d1f04700000a0308063a04600000a030d1d1f046000a0308060df1047000a030806122b04700000a08061211046000a03df080612047001403083e3d36047000a030806121d047
  | 7, 1, 7 => 0xb0a03060d1f047000a030f083406047000a03083ef2e4047000a2603080612047000a0308f2061204700000b0a03080d1d6000a280308060d047000008060d112a046000a03083e103d047000a033e3d471f047000a030800061204700000b0a03083406600000a0306050d04600000a0342060d046000a2608060d11047000a031c080d1d047
  | 7, 1, 8 => 0xb0a03083e343d700000a2808060d046000a0308061291047000b0a033e3d121f7000a033e3d0d8e047000a7f08060d11047000a0308061204e17000a0308060d04f3700690a0308060d047000b0a3e3d0d1f117000b0a0308b0060d7000a03083e3d3a047000a030f080d1d047000b0a03080d96997000b1b0a0308060d700300a08060d11047
  | 7, 1, 9 => 0xb0a03060d1f6000a031c060d1f04700de0a0308060d047000a03083e3d7d047001b1c083e3d12047000a03080d1d11047000a03080d1d04f37000a3b033e3d12047000a0308340611047000a0308000d04197000a037f080612047
  | 8, 0, 0 => 0xa03083e3df50d04800000a0308a9060d0470003083e3d0d2a04e1800000a083d060d1104700000a260308060d04700000a033e0d961f04700000a03083ee00d047000a0308953d060d048000ac503083e3d1204800000a030800060d047003003083e3d0d2a04800000a0308973d0d047000a03083e3d0dda048000a2403083d060d04800000a036d3e3d0d04700000a0308f4060d047
  | 8, 0, 1 => 0xa26030f3e3d0d048000b0a03083e3d0d99800a80a03083e0d96048000b140a03083e3d0d800000a03083e3d29047000b0a03083e3dd00d800000a03083d0612047000a031c083e0d96048000af803083e3d0d048000a03083d060d042c800de0a03083e3d0d048000a03083e3d0df7048000a3303083e060d0480003f6083e3d0d2a0480000000308060d2a046000b0a03083e060d048
  | 8, 0, 2 => 0xb0a9c03083e3d0d8000a030f083e0d96048001b0a03083d0d9904800000a03083ec90d047000a2603083d060d04800000a03f608060d047000a03083e3d1204b3800000b0a033e3d0d1f7000a03083ee03d0d048000a03083d00060d04800000a0308060d04e1700000b0a03083e0d967000a03df08953d0d04800c503083e3d0d2a04800a80a033e3d0d1f048000a031c3e3d0d1f048
  | 8, 0, 3 => 0xa03083e0d9604ae800a70a03083e3d0d04800000a03083ea90de17000a0308953ecc0d04800000a3b033e3d0d047000a03a6083e3d12048000b0a031c083e3d0d800000ac50308060d04700700b0a03083e3d0d8000aa203083e3d0d04800000a037f08060d04700000aac083ed00d04700000a0308c70d9904700000a03083e3d36047000a0308a93d060d048000a03083e3d000d048
  | 8, 0, 4 => 0xb0a030f083e3d0d8000b0a083e3d0d11048000a0308b03e3d12048000a03083e3d0d04b68000b0a03083d0d99048000a03083e3d0db4048000b0a03083eb23d0d800000a033e060d1f047000003083e3d472a0470a031c0f083e3d0d049000a08b03e3d0d11048001b0a03083e3d12048000a033e3d0d1f04ae800001b1c083e3d0d04700ab0a03083e3d0d048000ba80a03083e3d0d8
  | 8, 0, 5 => 0xc80a03083e3d0d04800c60a03083e3d0d048000a083e3d0d11c404800000b0a03083e060d7000a033e3d0d1f1104800c10a03083e3d0d048000b0a03083e3d0dae8000b0a03083e3d12048000a03083e0d961104800a80a03083e060d048000a0315083e3d0d04800be0a03083e0d96048000a031c083e060d048000a03083e0d96f9048001b0a24083e3d0d04800710a03083e3d12048
  | 8, 0, 6 => 0xce0a03083e3d0d048000a0342083e3d0d048000a0308953e0d96048000b0a03083e3d0d118000a24033e3d0d1f04800000a03083e3d2b04700000a03080d9699047000a083e3d0d991104800001b0a0308060d04700140a083e3d0d11048000ac50308953d0d048000a03083e3d0d046c80000000a03080d1d046000a030f083e060d04800140a03083d0d990480000000a03083406046
  | 8, 0, 7 => 0xa03083e1296047000ad903083e3d0d04800000a0308343d06047000a03083d0d9904fa800000a03083e3d47047000a03083e3d0dd70480003083e3d0d2a04d6800000a3e3d0d1f11047000b0a03083e3d060d800000a0308b0060d047000a03083e3d129904800002503083e3d0d047000a03953e3d0d1f04800140a03083e3d1204800000a083e0d9611047000a03083e3dd012048
  | 8, 0, 8 => 0xa031c083e3d12048000a2603083e0d96048000b0a0308953e3d0d800300a26033e3d0d048001403083e3d0d2a048000a03083e3d0d04dc8000a0308953d0d04b38001b0a03083d060d048000a03083e060d1104800000a03083e343d04700000a330308060d04700be0a03083e060d04800000a03083d0d1d04700000a033e3d121f04700000b0a0308060d047000a03083e3d124f048
  | 8, 0, 9 => 0xa45083e3d0d047000a030f083e3d12048000aac083e3d0d1104800be0a03083ea40d04800000a0308060d990470000140a0308060d04700000b0a03083e3d127000a0f083e3d0d11048000a03083e3d12e404800000a03083ecc0d047000a03083ea90d96048000a0308e33e3d0d04800000b0a083e3d0d117000b0a03df083e3d0d800000a0308c23d0d04700de0b0a03083e3d0d8
  | 8, 0, 10 => 0xa083e3d060d11048000b0a03083e3d0de18000a261c083e3d0d04800000a031c08060d04700000a030806550d047000a03ea083e3d0d048000a03083e3d0d04d68001403083e3d0d042c8004c0a03083e3d0d048000a03083e3d1204ae80000000a03060d1f04600000a03083e0dd4047000b0a2603083e3d0d8000a3303083e3d0d04800240339083e3d0d04800000a03083e3d3f047
  | 8, 0, 11 => 0xa083e3d1211047000a03df083e3d12048000a0308953e3d1204800f00a03083e3d0d048000a08953e3d0d1104800000a0308060d04ae700000a0308060d0419700301403083e3d0d04800000a030f08060d047000a3b03083e3d0d048000a03083e3d061204800c10b0a03083e3d0d8000a03083e3d1211048000a03083e3d0ded0480000000b0a0308060d6000a033ea93d480d048
  | 8, 0, 12 => 0xa03080612046000b0a0308b03e3d0d800000a0308060d1d047000b1b0a03083e3d0d800300a083e3d0d11048000b0a033e3d0d1f048000a2603083e3d12048000a03083ef23d120480000083e3d0d112a04700001403083e3d0d2c700000a0308060d11047001b0a033e3d0d1f048000a03083e3d122b048
  | 9, 0, 0 => 0xb0a03083e3d0d0480a0308b03e3d0d0481b0a03083e3d0d048000a03083d060d0470ac503083e3d0d04800000a0308060d0460a03083e3d0d04e180a2603083e3d0d0480a03083ef43d0d048000a03083e3d120470a03083e3d0d042c8000a083e3d0d110470a03df083e3d0d0480a0308953e3d0d048000a03083d0d990470a2403083e3d0d048
  | 9, 0, 1 => 0xa03083e3d060d0480a03083e3d0d110480a030f083e3d0d048000b0a03083e3d0d70a031c083e3d0d048000a033e3d0d1f0470a03083e3d0d99048
  | 10, 0, 0 => 0xa03083e3d0d047
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 52
  | 6 => 60
  | 7 => 68
  | 8 => 76
  | 9 => 68
  | 10 => 60
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffc6320127ffffffffff0000000000001f800001f80000f000000000000000000000000000fffffc000000000000000000000000003fffc0000003ffffffc000000003fc03ffe0003ffe0003ff000000000039cdfed80000000000fffffc0000001f800001f80000f
  | 0, 1 => 0xfffffffc03ffe0003ffe0003ff00000000000001f800001f80000ff0f0e000039cdc6db9cdc6db32c0000000003ffffffc0000003fff000003fffffffffffffffffffff000003ffffffffffc0000000000000000000000000039cdfed8000000003fc03ffe0003ffe0003ff0
  | 0, 2 => 0x3ffffffe07ffffe07ffff0000003ffffffffffc001f80000ffffffffffc00000000000000000ffffffffffffffffc0000000000000003fffc0000003ffffffc000fffffc00039cdc6db9cdc6db32cfffffc0003ffffffc0000003ffffffffc00039cdfedb9cdfedb32f
  | 0, 3 => 0xfffffc03fc001fffc001fffc00f000003ffffffe07ffffe07ffff0ffffffffffffe07ffffe07ffff0000003fffc00000000000000000000003fffffffffffffffffc000000003fc03ffe0003ffe0003ff000000000000000000000000000000000000039cc00039cc0003320
  | 0, 4 => 0x1f800001f80000f000003ffffffe0003fffffffff0000003ffffffffffc0000000000fffffffffc0000003ffffffc000000003ffffffe0003ffe07ffff00f0f1ffffc63239246323924cd3f0f0e000039cdc6db9cdc6db32cfffffc0003ffe07fc001f803ff0
  | 0, 5 => 0xfffffc00039cc06db9cc06db32000000000039cdfed800000000000000000000001f800001f80000f000000000000000000000000000000003fffc63239246323924cd3fffffc00000000003fffffffffff0f0e000039cdc6db9cdc6db32c000003fffc0000003ffffffc000
  | 0, 6 => 0xfff0e000039cdc6db9cdc6db32c00000000039cdc6d800000000000000000000001f800001f80000ff0f0e000039cdfedb9cdfedb32f000003fffc001f803ffffffc00f000000000000000039cdfed8000000003ffff9cdc6d80000000000000003fffffffffffffe0003ff0
  | 0, 7 => 0xf0ffe000039cdc6db9cdc6db32cff00038383e01ff03e01ff03c0f00ff0070701f1f8e01f1f8e03cf00000000000000000001f800000000003ffffffe0003ffe0003ff00f0f1ffffc63201246320124cd0000003fffc00000000000000000000000000000000039cdc6d8000
  | 0, 8 => 0xfffffc00039cdc6dbffffffffff00000000039cdfedb9cdfedb32f000003fffc000000000000000000000000000001f800001f80000f0000000000001f800001f80000f000003fc03ffe0003ffe0003ff0fffffc00000000003ffffffc000000003fc7fffe0003ffe00ffff0
  | 0, 9 => 0x39cdc6d8000000003fffc0000003e01ff00000fffffc03fc001fffc001fffc00f000003ffffffffffffffffffff0000000707000000039fdfef8000f0f0e000039cdfedb9cdc6db32ffffffc0000001fffc001fffc00f00000070001f000001f000003c0
  | 0, 10 => 0xfffffc0000001f8000000000000f0f0e000039cdc6db9cdc6db32c0000000000001f8000000000000fff0e000039cdc6db9cdc6db32c000003fffffffffffffffffc00ff0fffc00039ffc6ff9cdc6db3fcf0f0e0000000000039cdfed8000000003fffc0000000001f800000
  | 0, 11 => 0x3ffffffffff00ffff8383e01ff001fe00fc3f0000003fffc0000003ffe00000000000000000001c0039cdc6d800cfffffffffc63201246320124cd0000000000000000039cdc6d8000000003fffc00000006320124000f0f0e000039cdc6db9cdc6db32c
  | 0, 12 => 0x3ffffffffffc000000000ff0f0e000039cdfedb9cdfedb32ffffffc00039cdffff9cdc6db32f0f001ffffc63239246323924cd3000003ffffffffffc0000000000fffffc00000000003fffffffffff0f0e00003fffffff9cdc6dbffff0ffe000039cdc6db9fdfefb3ef
  | 0, 13 => 0x3fffc0000003ffffffc000fffffc00000000003ffe07ffff0000003fc03ffe0003ffe0003ff0000000000000000000000000000000003ff8fffe071fffe071fff0000000000000000000000000000000003fffffffffffffffffffff0000000000001f800001f80000f
  | 0, 14 => 0x3fc03ffe00000000000000f0f0e000039cdc6db9cdfedb32cfffffc00000000003fffffffffffffffc00039cdfedb9cdc6db32c00ff0000001c1c0c39cdc6d830c000003ffffffffffc0000000000fffffffffffffffff9cdc6db32c000003fffffffffffffffffffff
  | 0, 15 => 0x3fc03ffff803ffff803fff0000038003fcc0003fcc0003f20fffffc00039cdc6db9cdc6db32c000003fffc63239240000000000ffffffffffffe07ffffe07ffff0000003fffc0000003ffffffffff00000000039cdc6db9cc0003320000000000000000000000000000
  | 1, 0 => 0x39cdfed8001f80000ff0fffc00039cdc6db9cdc6db32c000000000000000000000000000000003fffc633f924633f924cdffffffc000000000039cdfed800000000000000000000001f800000f0f0e000039cdfedb9cdfedb32f000003fffc001f800001f80000f
  | 1, 1 => 0xfffffc00039cdc6db9cdc6db32cfffffc0070001f8e0001f8e000f00ff038f8fe0e071fe0e071fc30000003ffffffffffc0000000000fffffc0000001f800001f80000ffffffc00039cdc6dbfffc7ffffcf0f0e000039cdc6db9cdfedb32c000003fffc63201246320124cd0
  | 1, 2 => 0xff00ff8f8fe0fff1fe0fff1fc3fff00ff8f8fe0e071fe0e071fc30ffffff8383e01ff03e01ff03c0f000003ffffffe07ffffe07ffff0f0f0e3fffffffffff9cdfedb32ff0f0e00000000000000000000000000000000001c000001c00000c00000000039cc00039cdfedb320
  | 1, 3 => 0x38003e01f803e01f803c0ffffffc0003fffffff9cdc6dbffffff0e000039cdc6db9cdc6db32c000003ffffffffffc0000000000ff00000000001f800001f80000f00ff007c7c1fff8fc1f1f8e03cf00fffc7c7c1fe00fc1fe00fc3f00000038003e000003e000003c00
  | 1, 4 => 0x3ffffffffffffffffffffffffffffc03fffc6dbfffc6dbffcff00fc00000000003e0e071fc3000000070701f1f8e0001f80000ff0fffc00039cdc6db9ffc6ff3fc00ff03fffc1f1f8e01f1f8e03cf00ff0070701f1f8e01f1f8e03cf000003ffffffffffc0000003fff
  | 1, 5 => 0xff0000000000000000000000000000000000000000000000000000f0f0e000039cdc6db9cdc6db32c00ff03fffc1f1f8e3ffffffc3cf00ff03ffffffffffc0000000000ff00038383e01ff03e01ff03c0ffffffc70701f1f8e01f1f8e03cf00ff03ffffffffffc1f1f8e03cf
  | 1, 6 => 0xff00ff8383e01ff03e01ff03c0f00ff00000000000000000000000fffffffc03ffff803ffff803fff0000007c7c1fe00fc1fe00fc3f0ff00000000000000000000000000000038383e01ff03e01ff03c0f00000070039fc00039fc00033e0ffff03f3f3ff1ffe3ff1ffe3fcf
  | 1, 7 => 0xff00038383e01ff03e01ff03c0fff0003fffffffffffe01ff03c0f0000038383e01ff000000000000f0f0e000039cdc6db9cdc6db32c00000070701f1f8e01f1f8e03cf00000383800000003e01ff00000000003fc000000003ffe0000000ff0003ffffffffffffffff03fff
  | 1, 8 => 0xfffc7c7c1fff8fc1fff8fc3fffffffffffffffffffffe0003ff0ff0003ffffe01ff03fffffffc0fff00000003e01ff000000003c0fff00038f8fe000703e0e071fc000000038383e01ff00001f80000f000003fffffffffffffffffffffff0003fffffffffffffffffffff
  | 1, 9 => 0x1f800001f80000f00ff03fffffffffffffffffc3cf000003ff8fffe0003ffe071fff000ff000000001f800001f80000f0000038380001f803e01ff0000fff00ff8383e000703e000703c0000000070001f1f8001f1f8003cffffffffffffffffffe01ff03c0f
  | 1, 10 => 0xfffffc0000001fffc000000000ffffffc000000000000000000000ffffffffffffffffc001f80000fff00038383e000703e000703c00fff0fc00039cdc6db9cdc6db32c00fffc7c7c1fe00fc1fe00fc3f000000070701f1f8e00000000000000000707000000001f1f8e0000
  | 1, 11 => 0xff0003ff83fffff03fffff03fff00ff03fffffffffffffffffffff0000007070001f8001f1f8e000fff00fc000000000000000000000fffffc707000000001f1f8e0000ff00fc0003e0e071c0000003c30ffff03ffffff1ffe3ffffffffcf00fffc70701fff8fc1f1f8e03ff
  | 1, 12 => 0x3fffc0000003ffe07fc00000ff0070701f000e01f000e03c000000000000000000001f80000f00ff0000001c1c0c01c1c0c030cfffffff3f3ff1ffe3ff1ffe3fcf0000038f8fe0e071fe0e071fc3000ff0000000000000000000000000ff0070701f1f8e01f1f8e03cf
  | 1, 13 => 0xf0f0e3fc03ffffedbffffedbfffff00038383e01ff03e01ff03c0f00000003fc001fffc001fffc00fff00038f8fe0fff1fe0fff1fc3fff00000003801fe03801fe0300ffffffffc73ffff8e3ffff8e3fff0000000000001f8000000000000000003ffffffff803ffffffffff
  | 1, 14 => 0x3ffffffc0000003fff00ff03fc73ffff8e3ffff8e3ffffffffc70701f1f8e0000000000000000383800000003e01ff00000fffffc000000000000000000000fffffc70739fdfefb9fdfefb3ef0000007c7c00000001fe00fc000fffffffffffffffffffffffc000
  | 1, 15 => 0xfffc0000000000000000000000000038f8c0000003e0e071c00000ff03ffffffff8e3ffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x77776c00000000002f7b6db7fff1111012120a51f800a51f80154f2222276802f7a4802f7a4803ff5fffffe4a4a52b25b652b25b6aba44444bfffd084924bffffffc000333327fc03fff6803fff6803fff888893ffffffffffd0849248000ffffff6b6af7bfdb6f7bfdb7fff
  | 0, 1 => 0xfffffffe4bfff6db7fff6db7fff77776f6b6af7bf802f7bfdb7ffff0f0e094979cdc6db9cdc6db32c44444a4a48a50480252b25b5545000001b5b5ad4da49ad4da49545888893ffffffffffd084924800044444bfffd084924bffffffc000222227fc03ffe4803ffe4803ff5
  | 0, 2 => 0x949508402490840248000999993ffffffffffdad5fa4954fffffffffff5afb7ff5afb7feabafffffffffffffffff5afb7feabaccccdbffff5afb7ffffffffc000fffffededfdefe7ffdefe7ffbbebbbbb40002f7b6db40000003ffffffffffffffffffffffffffffff
  | 0, 3 => 0xddddd803fc001b7fc001b7fc00a11110094950852249085224800aeeeefededf5ae07ff5ae07feab0000003fffd08492490849248000ccccdbfffffffffffffffffc00077776ffe4bfff6803fff6db7fff11110000000012000001200000a222227fc03ffe4803ffe4803ff5
  | 0, 4 => 0x9911032322e51fd00a51f80154f66666fffffffeda4bfffffffff5ccccdbfffffffffff5afb7fc000ffffffffff5afb7ffffffffeaba66666ffedfffe4a4bffe4fffff50e0e1f6b6863219246321924cd1f1f1e094979cde6db9cde6db32eaaaab5212252a95b4a51f802ab0
  | 0, 5 => 0xeeeefededf5ae07ff5ae07feab0808081b5b7bddfed90849248000bbbbb76b6af7bfdb6f7bf803fff8888924a4a52b25b4000000000000000121202101800210180044177776c00000000002f7b6db7ffff8f8f2dedfdefe7ff9cdc6db32c55554bfffd085b24bffffffc00a
  | 0, 6 => 0xfff9f2dedfdefe7ffdcde7dbb2e888892dedfdefe7fd08482480009999936b6af7bfdb4a51f80154ff1f1e1b5b7bddfedbbddfedb76f55554bfffdad5fa4bffffffd54f404041b5b5084924bbddfed8000888893ffffdeff7fd0849248000aaaab7fffffffffffffeda4bff5
  | 0, 7 => 0xf1ffe0d4d79ede6fb9ede6fb3aeff1103a3a3e51ff03e51ff03d4f11ff017170bf1f8e0bf1f8e17cf00000121200009000a51f800000222227ffffffeda4bffeda4bff50e0e1e4a4842201244220124890888893ffff5afb7fd08492480004440429695084824bdcde7d8000
  | 0, 8 => 0xf7f7ec94979cdc6dbfffeffffff000001b5b5ad4da49ad4da4954544444bfffd084924b5afb7fc00055554b6b68a51f802f7bfdb554f5511032320a51f802e51fd0154f66666ffe4bffe4803fff6db7ff577776c00000000002f7b6db6aba22666ffc5fffe484bffe48ffff5
  | 0, 9 => 0x44444adedd084824bdefe7fc00044444bfffd084924bffffffc00055554801b40009248001b7fc00aeeeeffffffffffffffffffffff544444bfffd084924bffffffc000f1f1e09497bddeedb9cdc6db76fddddd8000000125b400125b400a2222277802ffa4802ffa4803ff5
  | 0, 10 => 0xffffff6b6af7bfdb652bb5b6abaf9f9f2dedfdefe7ff9cde6db32e0000012120a51f8000009000000fff1e29697dcde7dbdcde7dbb2edddddbfffffffffffffffffd54ff0faf494979efc6ff9cdc6db3bcf1f1e1b5b718db6dbbddfeda22a44444bfffd084924bffffffc000
  | 0, 11 => 0xa50480154588666fa3a3e51ff0112a92b42b044444bfffd084924bffffffc00055554adedd8c5e24bdefe7fd10efffffe4a4a52b25b652b25b6aba4040409495084824b9cde6d800004040a4a4800000004220124000fafaf6dedfdefe7ffdefc6dbbbc
  | 0, 12 => 0x999993ffffffffffd084924954ff0f0e1b5b7bdddedbbdddedb76df9f9f094979cde7ff9cdc6db32e0e001f2b2861219046121904c51eeeefffffffffffff5afb7feab077776c00000012002f7b6db7ffff0f0e09497bddcedb9cdc6db76df1f7e094979cdc6dbbfdeefb7ef
  | 0, 13 => 0x1b5b50849249ad4da4800066666c0000000000252a05b6ab0aaaab7fe4bfff6db7ffe4803ff5aaaab64a4a52b25b652a0002ab0222227fc87ffe4a0bffe4a0bff566666e4a4a52a000252b25b6ab0111101b5b5ad5fa49ad5fa4954f0000012120a50d800a50d801545
  | 0, 14 => 0x888893fe4bfff6db50840000000f4f4ebffff9cdd6dbfffffff32c66666c00000000002f7a4db7ff5fffffffffffffffffdeff7ffbbe55ff4adedd9e5e2ebdefe7fd38edddddbfffffffffff5afb7fc00afffffffffffffffffdeff7ffbbe44444bfffdad4da4bffffffd545
  | 0, 15 => 0x333327fd23ffff803ffff803fff222227fc03ffe4803ffe4803ff5fbfbf49497defe7ff9cdc6dbbbe000001212021018000001000000aaaab494975ae07fd084024aab044444bfffd084924bffffffd545aaaab6dedfdefe7ffdeec24bbb49999924a4a52b25b4001200000a
  | 1, 0 => 0x999993ffffffffffdad5fa4954ff0fefcdcdf9efc6ff9efc6ff3bc55554a4a48001200252b25b400a1111012120a51f800a51f80154fffffffffff5afb7ffffffffeaba44444b6b680009002f7bfdb4000f9f9f3fffffffffffbddfedb76f111103fffdad5fa49ad5fa4954f
  | 1, 1 => 0xfefefededfdefc7ffdefc7ffbbcddddd80378001b5f4001b5f400a11ff00c4c512522a912522a828a999993ffffffffffd085b24800addddd80368001b5b4001b5b400af6f6ec94979cdc6dbdefc7ffbbcf0f0e1b5b79cdd6dbbddfedb32c000000000000000000000000000
  | 1, 2 => 0xff11ffafafe5fff1fe5fff1fd7fee00fe8e8f40e071f40e071e830ffffffebebf7bffb7f7bffb7fff222227fc97ffe4a4bffe4a4bff5f9f9f3fffffffffffbddfedb76ff1f1e000021092492109249222a1111000000841e000841e00110e606061b5b7bdcda4bbddfedb765
  | 1, 3 => 0x331103a123e51f803e51f803d4ffbfbf49497fffefff9cdc6dbffffff5eadedfdcde7dbdefe7ffb2e000001b5b5ad4da490849248000ff11032322e51fd02e51fd03d4f11ff917d7cbfff8fcbf5f8e97cf00eefc5c5c1ae00fc1ae00fc2b0222227e803f7a4803f7a4803ff5
  | 1, 4 => 0x888893ffffffffffdad4da49545fffffffedffffeffffffeffffff66006c0000000000240a05168301199017170bf1f8e0ad1f84154ff0f6ec94979cdc6db9efc6ff3bc11ff03fffdbf5fae9bf5fae97cf55ff4b7b78bf1f8e2ffbfdf57cf888893ffffffffffd0849249545
  | 1, 5 => 0xff99924a4a52b25b6401250280a44444a4a48000000252b25b4000f6f6eededfdefc6dbdefe7ffbbc55ff4bfffdbf5faebffffffd7cf99ff93ffffffffffd1a5b2e828aff9993ebebf7bffb7e51ff03d4fffffff7b7affbfdf6ffbfdf7fff99ff93ffffffffffdbf5fae97cf
  | 1, 6 => 0xff11ffababe5bff17e5bff17d7f55ff4a4a4812120a252b25b428affffffff6bffffdb7ffffdb7fff000000141408400480840048000ff110202024012502401250280a000001a1a1a50da01a50da01545222227fc03ffe4803ffe4803ff5ffff03f3f3ff1ffe3ff1ffe3fcf
  | 1, 7 => 0xffbbb7ebebf7bffb7f7bff03fffff9993fffffffffffed5ff4bd4f880003a3a3e51ff010009200000f4f4eadedf9cdc6dbdefe7ff32c1111013130ad1f840ad1f84154f44444bebe90009203f7bffb400044444bfe490840003fff6db4000ffbbb7ffffffffffffffff4bfff
  | 1, 8 => 0x11fffd7d7cbfff8fcbfff8fd7fffffffffffffffffffffffffffffff554bffffed5ff4bfffffffd4fbb11000002e516d000000003d4fee004a8e8f404070b40e071e800991103a3a3e51ff01a51fa0154f222227fdb7ffeda4bffeda4bff5ff1103b7b7ed5ff4bed5ff4bd4f
  | 1, 9 => 0x1155016160a51f800b71f8a154fddffdbfffffffffffffffffd7cf66226ffe8fffe4a0bffe4f1fff511ff016160b71f8a0b71f8a17cf551103a3a1a51fa03e51ff0154fee00fe8a8b40a071740a07168301133017120bf1f800bf1f8017cffffffffffffffffffffffffffff
  | 1, 10 => 0x999990000000125b4000000000a77776c0000000000252b25b6abafffffffffffffffffffffffffffee0002828340007034000702800fef0fe9e9fdcfc7dfdcfc7dfb3c00666c141408400481ae00fc2b00088017170bf1f8e0080904000000440171700809040bf1f8e0000
  | 1, 11 => 0xff3327ffa3fffff03fffff03fff11ff01f5f5bf5fae9bf5fae97cf1155017170ad1f840bf1f8e154fee00fe0a0a40a051640a0516830ffffff7b7a5abb5f6ffbfdf6abaaa00b4000240a05140000002830ffff4bffffff5ffebffffffffcf11ffb57170bfbf8f4bf1f8e17ff
  | 1, 12 => 0x44444adedd084024b5ae07fc00000ee0050501a000e01a000e028011110000000000000a51680154f11ff0050509e1e0e09e1e0e138efffffffbfbffbfff7ffbfff7fff00000084850040209004020800011ff00404012120a012120a028a99ff937b7affbfdf4bf1f8e17cf
  | 1, 13 => 0xf3f3e7fdb7ffffedbffffedbfffff554bebebe51ff03f7bffb7d4f00000001b400092480009248000ff1103a7a7e55ff0be55ff0bd4fff1103a3a3e51ff03e51ff03d4fffffffff7bffffdf7ffffdf7fff8888936b6af7bfdb4000900000077776fffffffffa4bffffffffff
  | 1, 14 => 0xa504800000000154533ff27fd73ffff8e3ffff8e3fffffffff7b7affbfdf65abb5f6aba440003a3a10009203e51ff00000eeeefe4a4a52a05b652a05b6ab0fffffffffffffffffffffffffff0044485c5c08400481ae00fc000fffffffffffffffffffffffeaba
  | 1, 15 => 0xeefc484812a00b412a00b42b044004a8e8d004020b40e071c00077ff6fffffffffaebffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 251 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 251 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 251 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 251 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 32
  | 6 => 342
  | 7 => 692
  | 8 => 350
  | 9 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xaabf774e
  | 5, 0 => 0xf97c8dc5edad8313d473950bd11178dbcc9e26dbb97552beb311cd9793e1d7d58ff4ff188e1102aa7bcca7de732f1df2695d56d66831483f67e3682b6418ddde5b59ff805832adb453f7956542d9af783f4f2c163f10e1e33b580ac53a9c9caa34cc81f41561022011a44c5c0c4c17f60b0d3e2307bd52e7077ac063073e8670
  | 6, 0 => 0x1cc226611c78d56f1b06fa8e1a97bec41a3434e119af1b21199d7ed518de6af8188f4a9e1882b9c9182810591787f848177ec4451775f8131714c9c9171207c816e096251629d01a150b05511498b2071473e7b213eef11613ea3dcc134bd7891338eb28131ee007130fd1811201c148116907480f8f1a800f8c32a00f3e44ab0ee2d7bb0edfb3a80e2720f10e0f6dfc0dea28e20dcc300b0da6626a0c4155830bfdae150b803e6e0a90e7360a67c6df0a0e356c09a939e609841dc7080b41ff07d227ef0768421a071c8bb706b33a5506082da805accd180586da780564785604e907d704cdff68041cb0b2040d20ee03ce0206011598fb004e55e0001ace22
  | 6, 1 => 0x3f6c7a553f2025833f0da0933ee899d83ee4063b3eb43a0c3ea9da373de594733dc3127c3c63d2b23c2651d93b9a33eb3b86e8ee3b65de983b5045f13b48894a3a4eb72b395088cf389bf1e938606f18378fbeef373fb1ad3650b58c3598650a336931483354679c32cc7af131656c422ffd0a902fceb5dd2fb774722e8e43342e2ac7832cebedb02cd16f7e2c6176a62c53a7b32bf4471f2bf30c372b6195862b5f6f4b2a190f7a2998fa042922febe291ebe18291d35fd29191ad6283571be273b134826f6379e26db50ba23abd3d622b178a321e4e0ab219ff2dd213d545d20f71a11209ebd731fd3d0861f4cd0e01e59c93b1df887911d82e6121d60c67e
  | 6, 2 => 0x655b3ffa64b85f0564a37fdb643d7e826412847e62cd8b676299e357612ddba35fe339615fcdf54d5f4e87715d326afc5c6681965c3ffb5b5c09f5595b42c8605b165a5e5b111b215a3dee8059e31c1259b3812f584f0de5580f410257c9586b56c33316565cf403561e5e57553ec519545fa333545b2b1a543c50a5541c756e5388ad9652f26d46521500fc50833dec505aaafb504f97584f57a8be4ef74fb94eaed78f4cfb3c664cb25c274ca323054c4aaf2c4bb1c20c4ae28abe4a9422ec491f711248f17c0348b0f5bf475329094708029a46ab30e6463248ef458ca4b145819f834475aa53446afc9b4419855942022b16417b4a43411cb88c40e57031
  | 6, 3 => 0x96bdeb8296bb9c4895991542956739109522caa693f48c1193578c7e934f15a88d9edeac8abe9bf18a87381b8a411c978a339e0c8a0ff7cc89c217b886c5d96784f7c67784d7f4cf843c29aa840c93f18374e6688354d3d28141bccc81335e3c812f768a80f6012e8077a16e803ffdc1802b13877f9f19c77f32e2677e3950b97e2ef0f77e2491227e05022c7d46c3127d0482d97c7540147be114577b94561f7a711e7c79da3c72764da55575ce0e247423c6f07334e58771a094d471774dfc6f4796026f322b5d6da8a3b06d1343496d0dd2e36c73003d6c4336a76bd92b57688db8266806f05667c9660567a9e667678ded1166837359665bd62c65be0931
  | 6, 4 => 0xd8980b33d89525d7d66a5829d5883793d586b1bcd08c0a65d048d377cf1a8e77cd6c3032cd60c52dcbb85c66c97cb8bac91a798dc85b50ddc7c5a4c2c48a1394c2cf8abdc1d689c2c1d1b5c3c13c061cbf5bf6a3bf19d0b2beaf836ebd50a719bb10f643bb0a870ab9dfc332b9ac7309b960d6cab954f35db8fbdba4b8365b59b80ddd6cb6d591c2b6774b40b5eb2170b5c08762b4d2950ab34d8af5b233098ab1d3aea5b1bda271ac91e039ab72e00eab5eb05cab3fc362aad173f0aa926bd0aa43fa9aa9b54883a8f2708ea7e2edaea41e36c6a3dc3de9a2a3e157a25b17ffa0cb1b1e9ffe2f779dc006719ad1024099579f5c99560b2798ef6bae98585ceb
  | 6, 5 => 0xfcab9aeefa3c9f94f675493df1a8c1faf19e660df0559f95efddc546eefb5e8ced900c2bec16ab29eaed96f9ea2c2850e9a847d3e8b30df6e6e5ffd4e359d63ee336c1b8e313cce1dc41a3d2dc076971daf75908da7ac945
  | 7, 0 => 0x9c35263099756880990f8f609902b6409882cc408ff05a508fc53820891ec880891d3ec0864d46d0854b33408454d4b08349b4c081316d5080ed28007e2970307bf696e07abb53c07682a9a074e261307058b910703f3cf06f9416206ea8bbd0693111505fc727d05b2c181059151ea0536ccb804f27c6e04ddda7904c322a404c274a204bc7839046c56c7044b352d043940480430805803e8c30e039c102d036bb562035deb4a03530d320351edf2034829b8032372e0030d0c7502e4cfa802d6b59702c3ed5002af43b60285c8da025be68501ff4f8a01dfc60501726cf101701e9d0102d32b00e3454100ddacaa00c98b4100bd337000573cff00086ca6
  | 7, 1 => 0x165ad6cc1654f8a9163e723d163d2d17161db57d160187df15af96a215a4ee66157dfeda14da2aa214b6dbab1495e0e614415da413db80c413c78e4e1396dcad1385109f137d159a135c295e1340795a12b3339512344f22122b7e3612210860121bdae2120d0f3e11bc74d31184775f1164664f11279cb410da0e1910839da1103c460b10177d200fee7d350fca58f60fa6d2650f78e3c40f7709dd0f61ea080f1bbb400eb4685e0df55ab60dac57240d69f8b30d63f2d70d05d0f30cc3752e0cbe7aec0c51f0e90c33e2950bd493c50bc14fd20bb79d450ba175da0b9cd77b0b82baa70b7f041b0aef37990ae162650a9c659f0a91bd830a4866b60a16fc3a
  | 7, 2 => 0x24b2ba812480d3f4240827ff23f414232372d72e2339e0ba22ee679722ed838522de30ef2277646121f97daf2121cb3720ec95f420e55250208cfc252086e9f02033c1e62014f6c6200418631f83d1e61f4becda1f36c02c1e706c7e1e6d07941d8d418b1d77aa761d618b431d5db8ab1d43e4121d19539a1cadccc41c82a3bd1c71e4881c71c5c21c47b4e01c1b4f211bfabb961bf5e1041bbca6341b9b41311b67a4511b636eb71b5175891b37b0251b0e17c51b0c98891ad303bf1a3b5f241a10d047199b8946195e111b19011df918fa936918e390c7187ebe001874ded0185335d21815c0da17d6d8f617710927175e0d311749637516d8fef7166030cc
  | 7, 3 => 0x35179ab5350b290e34ee810e34ec03d534a36984344ff52733f4f10c33a17ccc338d7ef433647ba33347b6d5329b889032607e9c3217d77231d0eae0315e05a53146c0d330fb2c2630c18748307b246930166e8630135575300dcf04300a6688300a1abb2fcb4e4a2f9746aa2f7fa1f82e2af0ab2e0997fd2d7813492d5f17022d5eedfb2d4504682d3c4e342d3495582cbc75032c8ec7e42c76e7bc2bc2e53a2ba205482b87e9732b869c4c2b405d7d2b2ee6b12b1eb7442a9806cb2a3acd562a11410629e4818d28fb3b442899f5ac27e6dd35278bc274278b7ca526c7b7642693eafa268b581725cbd6c32569381b255418142527852224fb646024e08d72
  | 7, 4 => 0x47c1715c47227eea46cefedf469d355e45fcb10745e4d3a8452d786c4526ec5444c98c5d44902830446036eb445891644434ab204407eea843cb35c743ab3743431c03ea42d1484942ac823a427d6d0042022b164184ea1f416ac39e4169f799412b806d40b0f8cf4082a543400baab23fd7371e3f0eeb613f0028873e200e373d1524cf3ce635953c7b95f63c766e513c3132a73c1464d73bb463f63b9a57fc3b8dcaae3b16ea0d3afb25093aee69c43abaf8233a6dfa2b398866643966a7d5395d73d239251d1238f0b75538d2c4af3886efc438087fa737754f5e37504bad36fcb22836e0758b36651c87366135503652973f35c8ed59352b3f49352a8716
  | 7, 5 => 0x5a6d6f615a3f1ea55a25d205599334d35982fb38581028af56e8d81e56b5b48c56899bc1558f404855813290556fe65c5547e0d55524e4bb5516707e54ab2a7e53c488b7539de95c5389b41e535ab97552c3a9aa522c4ca952008ad751f6d7a150874c9a50833dec506d3a004f7540004f502f464f45b4a34f331d4e4ed61add4eb1f7364eb158264eb01f0b4e8cd0c24e689a064e518d3b4e46ecdc4e1c98494e0cadc64e04f6154e04851c4df3ebce4dd2f6ac4db7fa7f4d3e1ed84d39769e4cc0bfa44c7b214e4c76b6584c3be6884bf7bf074bb1c20c4b01ae4b4afd6da54af7ca634aecf34b4aaa601149f3b1cf49c3ddf9495d7fa148f1b057486530d9
  | 7, 6 => 0x7079b4a670466ee96fd7a38b6f8e0c606f58f7c36f38a0916e65d2306e295eb96dd295a96d463c936cc13a4b6ba53ddb6b82e6866b172bc46afe209f6af397156a9793606a8fa54c69f325c9690d094068e881b568a5b5d26889e0736810f87c67886c8366dbb40166a1138a665459e065be093165901a06656aa6fb652fd1816510cceb64e7d4c564bc79c564922d3164273e8b6401096263e67dd563e0daa3635d557a62fb681961db3c9560ec502060c7496560c2b5c860ad96c65ff72cc25fbdf4475f8808855ee07f9c5e6ea8c25e0501665d7a1a175d5368da5ce399155c4b06835beec3b25b7572815b7212f35b2f385c5af313865a7aa1765a7289b5
  | 7, 7 => 0x89a81592896c9c9e88b84f9e88b0af2d880948ff87e4af5d87ad9e65879cb8be8739ef878737c49a867d1aa9867919248675d8e0861c2e0f8526bed284bff3fd84b54a5f847892e484606b2484347d0283f3d6cc82bdd06b8270df7782483f6781fbc9ec812d36fe7eef42687e1eaae87d9abf4d7d4e079d7d2177ed7cf509eb7ca12ef67c8c87a77bf64ce17b96437b7b4e07a07b22aca07ae5581c7a2dbd7279a807f87986da3c79487a0478273e62781936597713c9a176c17ca676abe47e763e52c0762ce7f9761b003275ca7dde753c5b7f74d11cd3730835df728c1df772395a8871bb6861713b0d9b7136584b710649c570d8bc90708d871c7080983d
  | 7, 8 => 0xac124d99ab968981ab16eafaaacff15ea92d4545a8cef8f0a6d67604a6b6a45ca6088ea3a5eb437ea57bca8fa56b255fa4b76caea3120dc9a2d4b0bba223182fa209c314a18772b9a13bc272a0a9e642a05f03809feab2169fe3b1b99fc2c2db9fb1a4939f25729f9ed323fe9ecddde99e33d7f09abb0fe09a6a86c499953cc1993a63059932bd7e98dce24797d9615c97acbdb19757991a97391e0297367750969d8629965c3bb794a40e8993da54a193b70d16934f15a892f479229221b04b91906ef99110daea90e58dab8ef38f198eec82708e51afca8e0787ad8db7dae48d6b3f788d31ab898ce75efb8c5bedf68a6c67b38a2516fc89d6565389c87fbb
  | 7, 9 => 0xd2c9cc93d2ba4439cf1a8e77ced0c6e8cebebf19ce708fc6cd3d5fe9ccb0237dcbedf5bbcad1201bca9c454fca6b1beac98fa352c7e261f9c742ca40c72db1fdc5f8d7a5c5baed76c50124e4c4eafe44c4d07e42c4a175bdc48290e4c463f80ac439c78cc4273835c3db220fc312e7aec2a9caabc1bd966dbfee87bcbfd56934bf9eb5febe514939be182959bc62989dbb364ee9bafc974ebace1b3bba61539aba24c1e4b89c9b0fb89a4bd5b7a1f54db777c4cfb6c1a914b680120eb6774b40b60abcf0b5b0056cb4c61983b4beacd4b3a6a8ccb35d4953b2b65ccfb223eb1aafa095e0af2af918af00f354adb58282ad4d4c94ac9d4b7eac65e7a8ac1fcc24
  | 7, 10 => 0xfde618fefd448e44fc6f12c9fc5978d2fb8e1198fa76bac0f84907b6f78d95e3f72cb833f6120cabf5bfe2c6f4bc1eaaf3b0c95ff2dd9cbef2c837f2f1e54d34f0f93e04f09f58b6ededfff3ed970bf3ea7e5a58ea2c2850e88f67ade77b7f87e668c321e5884dbce570b1e0e4ae3a4ae1912a41e08e32fbe0579b7fdfc2d3bfdf418d28de4a3759de4894d4ddda9d93db8b2296db33a2eadb234179db232ebbda6710d7d9ec8cf9d9a0bd29d8ac3a16d7e24f85d654ba97d6428c9ad60ff50fd58c1492d47bb19bd30b8ebad2f68b9a
  | 8, 0 => 0x11f56dd811aa665d11a74fbc1148f4dd1133706110fb98ac1082a12f0febf4be0fd78a7a0fccaf800f3fa5900f0eb80d0ebc67fb0e0815b50dd52f760dc84fe20d66cb710ce9471e0cd062b30c96cc030c773f860c5d09e50c0d30c80b06761d0b0609310adca4e30ab35a530a944c7d0a7c280e0a7b81a90a7084620a6e173a0a39349c0a318f150a1fa6d60a16d740098434f4090539cd089092cb0833f08107de885507db97c8075de7d0074f616d074f5184069910f8068a022605dedabf053879fc04d9263804c063540449746d03c5ab7202aad2c5029f3d0302364b0c0207384501dbcf08012c952501203cb5011ae94c00ddf2a30028e6e600274461
  | 8, 1 => 0x340a2dc332624d2e321af59831f62cad31cd2cc2315793513152d1b92e5ad0f42d964cd22d5db3a82bce990a2b7606152b6edaf12af013f42adb030f2a4383fa2a23fcd82a134ad929c1469029bd37e2299e18fb298a64c9295bdc9b28e43b1e28c93b4a2770017726404a902629e4ba25c7729b24ebbc022406283b23511c7e224ab559217a73ff214e70321f714bb31f6c42e51f598dcd1f233dd11f1de2f31dedaf2f1d6cc1251d29cf891c4f9d401bfa5e071bf722341b7a5e6c1b636eb71b5837d81ac0a6871a0a904719cec22118d249fc182316f117d0b1b8179e925315c9f8f4143b447a13f1825713d5d6711398ef5013172ba7127e08431203cd3d
  | 8, 2 => 0x53f686ff52d9dbb35288adbf5259d3f650f2b44d4ffe14ad4f47666b4f3dc68f4f23b3f54d654bd94d1f0d0a4c197ce34beff0934b68370a4a3e12424982a83a493fdda948c765d448729a8747aa86504747e7a84732c7a14719203d465f83814518904744bce07c43007ac44299814b41cf4a9240fbaa5140e84f8e404f1c0b3f6bf1183f3c68383f22939f3ef803273e26646d3d79f0be3d421e443cecc7523ceb48163c82caf53c7335f03c1a0eb13bef7fd43ac240543aba23513a709d813a5d6d8d39b5888338e13390375cae673739210536b8da2f36b1ba41368e2cd035d682b235a63ddb35758c3a35670a11353ad8eb351f28e734fd8f9434d35694
  | 8, 3 => 0x7c64df8a7c5139427b71e46078684b4e775fe21d76f5200b75a33844757c98e975799391744b2fc67265fc27724be98d712eded371246430710a8b91709007b3704437e36ffb47d66fe334a96f96aa0c6f18262b6e9f6f316c79909a6a43e06669a020e9687be4eb67c38335670c27f966a83bea6684927765a9e554658d4dec6589e6d0648b31c763e0daa3632cf89862374db161ea5a3f61aab76f6123ef475ffebdc45ec4e5225df314645d9313835cd9d4965ccd19515c99a7b05c0969285b642e405b03cc9f5ad63cb15ab1743c5a659f5159b66268583fe4dd57071c3856f6dacc56cab36256be7b5a5682191155802c5955432b3054faa4b6547a381d
  | 8, 4 => 0xc401c7bcc31a71ffc28895cfc23db30dc1c961a3c1a17268c1905420c0b1d38bbca76cc7bc99bf6dbc493651bb73ec4eb94a71c2b917cd8fb91526ddb8d96746b5a4b481b4005fd8b36f1e86b0b44b01aec60e88ac905a35ac03c689aba72f48aa8f5ebaa9167427a854886da69ea38aa6132c8fa44f8f04a25b17ffa0d911b69f796eda9ea809f79d74f3089b27299198a02c33988a940b980b9786971b0b0c96fab7b992e93b1e92e0a5cc92b76c1d92251e769117501e90bdf752904481bd8d6196138cf9d90f8cf5db518c7642ed8aebb8cd887fc317879cb8be86ef7c7883f51b8581825f1680bf2f297f32e2677f3218677e66cd0b7e29b6107cd1c313
  | 8, 5 => 0xf76ac41ff4ea3e47f4d53b27f4a87c20f498f3c6f3f6e394f1968e40f0f93e04f0af7675e92179cde90c618ae6c9add1e605e7c2e48b24f7e39c45fae3643a5ee1b418c1e02ff8c6dff6d8e6d980a4dad8a058a1d85ec19bd4950c5cd4029aa7cf94320fcf2bfc21cd75390ecb0bf4d2caada87dc749d4ec
  | 9, 0 => 0xd292fa8ec439c78ca11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e586cdc5d3dd5d1c13d421e4431caa44b2eaf124015d5932113753dcd0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x40100
  | 5, 0 => 0x21a4221860c000000010040000000000000080000000401050000000000000000000000001000ce88086181800000004010000000000802040000000100408000000020082800006548420600000000802000000000100400000000020080000000004010200000000802000000000100414000000020082800000004010084992202188060000195210818000000000002424dd100c940350b28ca880806000000010041542ca32a20201801951010c303000000008020000000001004000000000200828000000040102
  | 6, 0 => 0xb10840c0010012058c0c0000000000008000000040105000004201c40c00000001004140000000000008011c6544030300000000082000000000100400008c232201818000e100c930300034050806060036440450c0c00071b220181800000000000100000ca90840c0006840424c0c00c48800b18180040028c1303000000a90840c0010118354c0c000230a0b181800002101220600000202284060076440450c0c0000034201018000000000001000382ca2860600000001004080000232201018004004816303
  | 6, 1 => 0x1322022860600100c1058c0c0000000000020000000040105000000000000800100d5038c0c004e32a20181800000004010500202090806060000000000010006eb282018180099100d4303000004201c40c0000000100414000002a4210300016100c93030000000080204000000010040000023126298180000314042030022a2002c6060067440058c0c000b080071818000000040100000002002c40600000000000100000080091018000046484206000002002c406000001a10080c0000000000000000000000001
  | 6, 2 => 0x60000000000000006c8808a1818000000000001003b22022860600100d8454c0c000f08084981800000004010200000000802000036440450c0c008eb2a201818000a1010c30300000000802040000000000008006488009181800dd1001230300000000000080007059450c0c0000000200800005c06514303000800502c6060000095120818000000000002000000000410200000000000080000000000010000f0800b1818000035040203001380a88060600100d5350c0c002022a8a1818000010012203
  | 6, 3 => 0x2c0d0806060000000000004004c8806a181800161010c3030000000080204004641a100c0c00000000000080004464543030003405080606000000010040800200140b18180000000000010003cca8806060010105038c0c006eb2820181800046550130300000000000020000000100400000000020080000403541230300000000802000000000000014008e880849818000065484206000000008020a0000000000010000000020082800dc06840303000000008020000000000000040086834201818000000000004
  | 6, 4 => 0x3c2002c60600000001004000000000000020000010016203000808c1aa6060027055010c0c00201aa64981800000004010000080c602c606000000010040800000000000080000068842060021a202186060070519100c0c0000000200810000065484206000004221840c000000000000400c488086181800000004010000000c090840c0065440430c0c0000080091018000000040102001b80d0806060000084350818000021a42103000000004010000000000000020007840038c0c0000000200800011d65040303
  | 6, 5 => 0x8020a0000000000000000f0800718180000000401020021a4221860c000001a2108180000000200800010c424c9303000000008020a0006901100c0c00200140b1818000060484206000002a89040c0042440038c0c000000020080000000004010000000000802000065195100c0c0000000000020011d65040303000000008020a00000001004140000302421030000000000004000006c90840c0000000000004000f080071818011846440303000002002c406000009521081800203020b181800002110c206
  | 6, 6 => 0x148c88060600000000000100000000200810004003816303000000000000200360d9100c0c000000000002000000000000100000000802040007840058c0c000032a421030004036441303000000000000200000000000040000000000008000000000004003202002c606001000a434c0c00000002008100000000000010031a2002c606000000010041400000000000080189100d030300080caa1a606000000000000400ca880649818000065484206000002002c406000000010041400ce880861818000010016203
  | 6, 7 => 0x20024406001000e058c0c000508007181800002111520600000000000080005919100c0c006eb2820181801d900806303001b80a880606000000e2108180000000200810000000040105000002001c406000000000000000000000000000000068402030021a2002c6060000084450818000f08007181800000004010000000000000020007840048c0c000000000000800161010930300000000000020002840038c0c008e9b22018180000000000010000000080200003541a100c0c00e00b2011818019465440303
  | 6, 8 => 0xb10840c000000000000400ec80403181801c5430043030000000000000000001a10080c00000002008000000000401000000000000004000000010041400c4880861818000000000001000800702c606000001a10080c0000000200800019d100163030013aca0806060000000000010000000020080001d9100d4303000142001c606000004005880c0086880861818000010012203000008c080406000000010040000203120b18180000654402030012a20192606000000010040800001080b1030001e1000e303
  | 6, 9 => 0x8020a0010012058c0c00c68800b181800403611530300000000000020067440324c0c00000000000080000100162030013aca0806060000000000010000000020082801c543404303000000b10840c0000000000004000000000002000000004010500024050806060000195210818000f080649818000000040100000000d080406003540a100c0c000000020081000000004010000000ca90840c000000010041400000800b10180000000401050019220218606001000a058c0c0000000200828000000000004
  | 6, 10 => 0xf0800b181800400480e30300138ca8806060000000100400002022a8a18180119100c9303000000a90840c0032440424c0c000032a4210300000210152060000000000008000001a10080c000f080861818010d1010c30300034050806060000195210818000f0800b181801891010c3030000000000008000004003880c0000000000008000000040100
  | 7, 0 => 0x8000000000000c000000000002000000284020300000ca88040600000000000100000202201018000006840203000002002440600000000000040000000200810000000000001000000702c40600000d042480c0000202201018000000000004000000001420c000018440480c00000148290180000000000010000080a00406000004005880c00000000000080000100d02030000000000004000011810080c00000000000080000000000030000000000002000000000000000001080b1030000000000002
  | 7, 1 => 0x2000004032480c00000002408300000210d4206000000000000200000d535080c00001aa201018000010012203000000001c20c000001510080c00000040910180000000401000000000080200000001a10080c000000000000800001000e203000000008020a000008501080c0000000000008000004804203000000010820c000000000000800000320310180000000000010000009212406000000405880c0000034201018000010016203000002ca28406000000000000c0000000000008000006884206
  | 7, 2 => 0x2001c40600000c010080c000000c021018000030040203000006c080406000011521081800000240210180000028402030000000000002000000000000400000000a883000000000000600000000000020000000000004000020a0210180000000000010000000000006000000603880c0000014091018000000000001000006a808406000004005880c000003464901800000000000300000010804060000000100414000000000002800004644020300000c00aa406000010d43080c0000308609018000000000004
  | 7, 3 => 0xa00000d810080c00001326a10180000000000000000000000008000000640480c0000188421030000010012203000002012a406000010010080c00000000000080000010542030000000000000000011835480c00000804a90180000100c92030000000000000000011545080c0000080209018000010016203000006c880406000000000000c00000800b1018000000000003000006a880406000000e05880c00000000a8830000015454203000000000000c00000000000140000192849018000045440203
  | 7, 4 => 0x40000000000004000018220101800000480e203000000d0804060000000000000000020207101800001010d2030000000000002000000a10080c0000302241030000000000003000000010820c000010501080c0000000000008000002848206000002002c4060000000000004000000000000800000000a1060000000000002000008110080c0000000000008000041416203000000000000000000000000140000080849018000000040100000000000000000000000000080000328201018000001812203
  | 7, 5 => 0x60804406000004005080c0000034421030000000000001000000000000200000c010080c00000000000080000100c9203000006a880406000000003841800000240b1018000012094206000000d09040c000000000000c000022a0510180000000000060000000000002000000005841800000000000100000000000020000001192406000004003880c000001c0210180000604842060000000000008000000a10080c000000000000800000004010000000201a8406000004005880c000022a011018000016002203
  | 7, 6 => 0xa000008501080c0000000000008000000000001000002ca284060000000000010000018a621018000000000001000000002a20c00000d945080c00001088610300000000000040000000000002000001a10080c0000232201018000010041203000002a808406000018121081800003120b10180000600c5203000000002a20c000001901880c00002306a90180000001141030000020024406000000632480c00001aa2010180000000401000000000000002000004005880c0000308409018000000000001
  | 7, 7 => 0x6000010d10080c000000009081800000004010000000202184060000000000004000000000002800001010d203000000d008406000004003880c00000000000180000028402030000000000002000000010041400000800710180000000000010000084880406000000021041800000000b08300000000841060000000000002000001a10080c000000c0b1018000046040203000000008020a000000000001000000000000200000068842060000000000002000011910080c000020a02101800001000e203
  | 7, 8 => 0x2000004043480c0000000000020000000000005000000000000200000000000040000080091018000006006203000006a81c406000000000000400000002008000000000841060000020218406000001240480c000000c0910180000264d4203000000001c20c000000010041400001920b1018000032448206000000010820c00000000000000000000000008000000000001000000900840600000000000100000000200828000010012203000008a82c406000000e05880c00000808a1018000000000002
  | 7, 9 => 0x4201c40c000000243080c000001c201018000010114203000000008020a000004032480c000001420101800002100e20600000201a8406000000a05880c0000014011018000000000004000000ca28406000011910080c00000aa421030000000048106000000000000400000000000180000000020800000000000004000006c10840c000000000001000000002008000000654402030000000000006000000205880c00000b2011018000000000001000006a9a840600001952108180000000000020000000040102
  | 7, 10 => 0xca080406000000021041800001b28a1018000006804203000000000000800000840548180000034201018000000000004000000010820c00000000000140000000000008000032404203000006c22a40600000001204180000000000010000015404203000004202c40c00000000000040000000000018000000000001000006ca28406000010110080c0000014861018000000000002000006482440600000000000100000034201018000000000004000000000820a000018041480c0000000020818000000000001
  | 7, 11 => 0x8020400000d504880c00000040b10180000000401050000000000008000004003880c0000000000020000006804203000000008020a000011910080c0000000420830000046440203000000000000a000010501080c0000000200800000000000005000002012a406000000000000400000000000080000010c120300000c090840c000019510080c0000000000020000000084106000002001c406000000010040c000010a021018000000000001000000008020000000001004140000000000008000000040100
  | 7, 12 => 0x2019240600000c130080c000003203101800006544020300000ca08040600000000000040000000000008000000000003000008c90840c000000000001400000002008000000264d4203000008602c40600000000000080000300429018000000000004000000010820c000010010080c0000080071018000000000004000000502c406000000010041400000800b1018000006840203000000010820c000000000000400000142010180000000000010000000000000000004005880c0000000000000000010014203
  | 7, 13 => 0x6a88040600000002104180000034201018000002840203000000202c406000004004880c00000800b101800004350c203000000d08040600000000000040000000000010000000000001000006a88040600000001004140000000000030000005414203000000008020a000018943080c00000002008180000100c92030000000000002000000010041400000000000180000000121030000005004406000000000000400001080b1030000000000006000002002c406000009910080c0000000000008000000000001
  | 7, 14 => 0x800000000000040000000420830000000040102000000000000800000000000100000000000008000000000005000000000000c000000000000400001080b1030000000000001000000000820600000002104180000080091018000000000001000000002c206000004805881800003020b1018000043004203000002021240600000000000080000014021018000000000001000008c1aa406000000000000800000800b10180000354c920300000ca880406000000000001000003180b1018000036440203
  | 7, 15 => 0x6000000000000c00001322010180000000401050000000000004000001901880c0000000420830000000000003000000000000a00000001004140000000000008000000000001000002002c40600000000000080000034201018000021016206000000000000800000000000000000034021018000000040100000000d08040600000000000040000000200810000000000004000000d080406000000a05880c000000000002000004240e2030000020028406000000205880c0000000000000000000000005
  | 7, 16 => 0x100c406000000000000400000000000100000000000010000000000006000000000000400000808690180000000841060000000000002000000000000400000000000080000000000010000000000002000001a10080c0000132201018000010016203000004201c40c000000a43480c00000000000080000000000020000000000006000000000001400000140210180000624d0203000000d080406000000243480c00000808610180000000000010000000000006000000a10080c00001b2201018000000040100
  | 7, 17 => 0x1c206000004005880c00000344210300000000000010000020228406000004005880c000021a0b1018000000000006000000d10840c00000000000000000302421030000000040105000002a808406000010905880c000001407101800001000e2030000000000000000001a10080c00000802090180000000000010000000000002000004005880c000000000001000001000e203000000008020a000000e05880c000010807103000000000000100000ca10840c0000084054818000000000000800002100e206
  | 7, 18 => 0x600000002104180000108071030000000806203000006492a406000000e12081800000000b08300000100d1203000000d10840c000000004840c000001c0b1018000000000004000000502c40600000001204180000000000008000006840203000002001c406000000000000400000000000080000000841060000000000008000000000001000000000000080000100162030000000000008000000000000400001088690300000100c9203000000508040600000000384180000000000010000000000005
  | 7, 19 => 0x5080406000008405481800000800b1018000021015206000002002c406000018943080c000001c0b1018000000000000000000000000200000000000000000000000008000010012203000004201c40c000000601080c00001080a90300000028402030000000000008000000005840c0000000000008000000040102000000d080406000000a10080c000021a8610180000100412030000000000006000004805481800000140210180000100162030000000000004000008421481800003002a901800002110d206
  | 7, 20 => 0x8000001a10080c00000800b1018000000040103000000000000a000000021041800000042010180000028122030000000000002000000000000800000000000080000264402030000000080204000004043080c0000000000020000046040203000000000000a000000a05880c0000000000030000000000001000002002c406000000005841800000080b1018000000000001000000010820c0000000000010000000020081000000684020300000202184060000000210418000008007101800001010d203
  | 7, 21 => 0x600000840588180000000000008000000000000000000010820c0000000000014000031a0b101800000008410600000000000020000084430818000000020080000000000000100000ca08040600000000000100000000000020000060484206000000002c206000004025480c0000034201018000000000005
  | 8, 0 => 0x4206000000000000400000000908300000000841060000000000008000000000000800000000000080000000000010000000080206000000000000400000000000080000000021030000000000006000000003840c0000000050818000000000001000000000000600000000000040000000030818000000000001000000021a206000000000840c00000008088180000000000010000000000004000000003840c0000000820818000000000002000000002420c000000001840c0000000860818000000000004
  | 8, 1 => 0x2000000002840c0000000000008000000004103000000000000c0000000000018000000002081800000008410600000002022060000000000004000000000000800000000e1030000000000002000000000000400000000000180000000411030000000080206000000001840c0000000240830000000109103000000002c206000000000001000000000000080000000401030000000000000000000045440c0000000090818000000000005000000000000a000000003840c0000000600818000000016103
  | 8, 2 => 0x4206000000001040c00000002008180000000041030000000024206000000002840c000000000003000000000000200000000000020000000000018000000000002000000001610300000001a8206000000010040c0000000010818000000084106000000000000200000000000100000000000008000000000005000000001c206000000005840c0000000050818000000000000000000000000800000000000080000000010818000000000005000000022a206000000001840c00000004a8818000000000001
  | 8, 3 => 0x2c206000000045440c00000000708180000000c0103000000000000600000000000180000000200818000000000001000000002c206000000000001400000004208300000000c9103000000000000c000000000000400000006a8818000000015103000000000000000000000000000000000070818000000040103000000000000a000000000000c00000004208300000000000060000000000002000000005840c000000024083000000000a1030000000202206000000000000c00000000308180000000d0103
  | 8, 4 => 0x8000000000001400000006a08180000000000030000000182206000000000000c0000000050818000000000001000000020a20600000000000180000000200818000000000006000000002c206000000020440c00000000000200000000041030000000000002000000000000c0000000200818000000000003000000009020c000000040040c00000000000080000000401030000000000002000000025440c00000000000180000000401030000000000006000000005840c0000000000030000000084106
  | 8, 5 => 0xa000000000001800000000000080000000000060000000008206000000010040c000000000002000000000e103000000010a2060000000000018000000000002000000004110300000000aa206000000000000400000000000200000000061030000000000002000000010040c00000000908180000000d51030000000000000000000000000400000000000080000000141030000000000006000000000000c000000000003000000000410300000000000080000000000004000000000000800000000e103
  | 8, 6 => 0xc000000000000000000000000180000000021030000000080206000000000000400000000000200000000000010000000000004000000043440c0000000000008000000000003000000000000400000000000180000000860818000000040103000000000c20600000000000140000000000010000000000006000000000000c000000010040c0000000090818000000002103000000000000c0000000000014000000000000800000010c103000000021a206000000003840c000000003083000000000a103
  | 8, 7 => 0x8000000005040c0000000000028000000000005000000000000c000000000000000000004a8818000000000001000000000000200000000000180000000070818000000085103000000000000a0000000000014000000020081800000000000600000000082060000000000008000000000000800000000000600000000aa20600000000584180000000000008000000000001000000001c20c000000000000c000000064881800000000a10300000001a8206000000001840c0000000000030000000002103
  | 8, 8 => 0x28206000000000000400000000000100000000161060000000024206000000000000400000000b0830000000109103000000010820c000000000000c0000000000020000000000004000000000000c000000004840c00000000108180000000161030000000000006000000001841800000000000280000000000050000000192206000000005841800000000000180000000c9103000000000c20c00000000184180000000070818000000040103000000002c20600000000184180000000000030000000016103
  | 8, 9 => 0x1c206000000010440c0000000000008000000000001000000002c206000000003840c000000000002800000000e1060000000000004000000005441800000000000080000000000060000000000002000000043440c00000000000300000000000060000000080206000000005840c00000000708300000000401030000000000006000000001840c0000000050818000000000000000000000000a000000000001400000000b0818000000016106000000000000000000000000080000000200818000000000001
  | 8, 10 => 0x1800000000e1030000000000006000000002840c00000000a88300000000401030000000080206000000005840c00000000a88300000000151060000000014206000000000000800000000a883000000000a106000000000000c00000002104180000000000030000000000006000000001c20c000000000001000000000000300000000000010000000000002000000005840c000000064881800000000a103000000002c206000000045040c00000000b0818000000000005
  | 9, 0 => 0x6000000000000c00000000000180000000000030000000000006000000000000c00000000000180000000000030000000000006000000000000c0000000000030000000000006000000000000c000000000000c0000000000018000000000006
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_78 roots_78 5 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 2 => checkCutEntry dom_94 roots_94 6 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 4 => checkCutEntry dom_113 roots_113 5 s ws hint
  | 5 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 6 => checkCutEntry dom_119 roots_119 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_78 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_94 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_113 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 23 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 23 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_224 : ∀ i, 224 ≤ i → i < 232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 224 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 232 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224))))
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
private theorem z7_400 : ∀ i, 400 ≤ i → i < 411 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 400 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 411 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)))) (range_split (range_split (range_split z7_208 (range_split z7_224 z7_240)) (range_split z7_256 (range_split z7_272 z7_288))) (range_split (range_split z7_304 (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 z7_400)))))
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
private theorem z8_192 : ∀ i, 192 ≤ i → i < 205 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 192 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 205 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 23 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 23 → Z 9 i = true := (range_split z9_0 z9_16)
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
  scr dom_127 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 6 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_127 goalM s xsM) : False := by
  have hmin : 6 ≤ s := by
    have hl := run_len h; change 7 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_127 roots_127 goal_127 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_127 goal_127 := by
    have h0 : isConstB dom_127 goal_127 = false := by decide +kernel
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

end S_127

theorem low_127 : Lower dom_127 roots_127 goal_127 11 := S_127.noCircuit

def target (x : Fin 7 → Bool) : Bool := (340282366920938462299710539973236146176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [11, 3]⟩, ⟨.and, [2, 12]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [9, 14]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [15, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 7 target 11 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 7 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 128, dom_127.testBit r.val = true →
    roots_127.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_127.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 target t → 11 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ roots_127, Avail mask256 roots_127 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates roots_127 hfan 0 roots_127 roots_127 rfl hsup0
  set out := (execN C.gates roots_127).getD C.output 0
  have hout : out &&& dom_127 = goal_127 &&& dom_127 := by
    apply Nat.eq_of_testBit_eq
    intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    cases hd : dom_127.testBit r with
    | false => simp
    | true =>
      simp only [Bool.and_true]
      have hlt : r < 128 := by
        by_contra! bad
        have z := Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : dom_127 < 2 ^ 128)
          (Nat.pow_le_pow_right (by decide : 0 < 2) bad))
        rw [hd] at z
        contradiction
      obtain ⟨raw, truth⟩ := row_data ⟨r, hlt⟩ hd
      have h1 := execN_bit C.gates roots_127 r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [raw] at h2
      have hgd : ((execN C.gates roots_127).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates roots_127)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (ptN r)).trans truth.symm)
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates roots_127).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : dom_127 &&& mask256 = dom_127 := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& dom_127 = goal_127 &&& dom_127 := by
    rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63, hout]
  have hncT : ¬ IsConst dom_127 goal_127 := by unfold IsConst; decide +kernel
  have hnc_m : ¬ IsConst dom_127 (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hwsD : ∀ w ∈ ws, Avail dom_127 roots_127 w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 dom_127, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach dom_127 roots_127 0 roots_127 from rfl) hwsD
  have hL := low_127 q next hq (avail_of_eq houtm hav_q)
  show 11 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_101493__k11_aux

theorem PEqualNP.Outside.V_meta_101493__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462299710539973236146176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462299710539973236146176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101493__k11_aux.upper, PEqualNP.Outside.V_meta_101493__k11_aux.lower⟩
