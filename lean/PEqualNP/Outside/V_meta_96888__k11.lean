import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96888__k11_aux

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

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x3ffffff3fffffff03ffffff3fffffff03ffffff3fffffff03ffffff3fffffff
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x377577737777777037757773777777703775777377777770377577737777777
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x757777707577777377777773777777707577777075777773777777737777777
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xf5f5fff0f5fffff0fff5fffffffffff0f5f5fff0f5fffff0fff5fffffffffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0x3ffffff0fffffff03ffffff3fffffff03ffffff0fffffff03ffffff3fffffff
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x357577707577777037757773777777703575777075777770377577737777777
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_62
def pairsG : List (Nat × Nat) := [(30, 14), (30, 22), (30, 26), (58, 26), (30, 28), (60, 28), (58, 42), (60, 44), (62, 46), (58, 50), (60, 52), (62, 54), (58, 56), (60, 56)]
def r1sG : List Nat := [30, 30, 30, 58, 30, 60, 58, 60, 62, 58, 60, 62, 58, 60]
def r2sG : List Nat := [14, 22, 26, 26, 28, 28, 42, 44, 46, 50, 52, 54, 56, 56]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [68437050002958]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 1
  | 4 => 8
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x5d7c336c
  | 4, 0 => 0xafcfd194778b17a15982015a3bc12e061ded6f73133703840de69173012aba31
  | 5, 0 => 0x9e7b792b482da8f13a2c7bed1ded6f731a3d9d910c99170a01e2ab1b
  | 6, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88888888888888895555555400000002a802a802a802a805050000050500000888800008888000154000000000000028282828282828284400000044000000
  | 0, 1 => 0xaa00aa00aa00ab5554000155540000888888888888888c40044004400440000aaaaaa00aaaaab54000001540000028002800280028005555000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x6a1d4a21746a1c4617b46a1746a9748547465434
  | 5, 0, 0 => 0x6e51d56e51c56ea17506a1746e17f56e51756e5975
  | 6, 0, 0 => 0x6e5175
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6d7ffe8fffedb76d7ffe8b6ddb5f
  | 0, 1 => 0x3fff9281b5f0003fffb6dffe8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2d3ffc0c7f4c32283b00036cc00c
  | 0, 1 => 0x380be3ed2c014d3f0f03c06c7e00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 7 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (15, 13), (45, 13), (15, 14), (30, 14), (19, 17), (19, 18), (23, 21), (23, 22), (30, 22), (27, 25), (27, 26), (30, 26), (58, 26), (30, 28), (60, 28), (31, 29), (61, 29), (35, 33), (35, 34), (39, 37), (45, 37), (39, 38), (43, 41), (45, 41), (43, 42), (58, 42), (45, 44), (60, 44), (47, 46), (62, 46), (51, 49), (51, 50), (58, 50), (60, 52), (55, 53), (61, 53), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 15, 45, 15, 30, 19, 19, 23, 23, 30, 27, 27, 30, 58, 30, 60, 31, 61, 35, 35, 39, 45, 39, 43, 45, 43, 58, 45, 60, 47, 62, 51, 51, 58, 60, 55, 61, 55, 62, 58, 60, 59, 61]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 13, 13, 14, 14, 17, 18, 21, 22, 22, 25, 26, 26, 26, 28, 28, 29, 29, 33, 34, 37, 37, 38, 41, 41, 42, 42, 44, 44, 46, 46, 49, 50, 50, 52, 53, 53, 54, 54, 56, 56, 57, 57]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 17
  | 6 => 51
  | 7 => 24
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf4e62154eefd322cedd768a9c68a8c93bbdf9a99a01763467cac07e379c47755657aaf43642d549163c283343b82b6003804c3b42393bfa61504d43403e2848e008f488c
  | 6, 0 => 0xff1a6c23fdf4a2a0f3181916ea4b3d73ea4304a0db2c04c2d8ec7b58cf352890cd0d9aa2bd15572db9653685b0b62913ab768fc9a72c9b13a58da0a1a467d71e902d5b0c84689b4d79cd3ffc7742741f740114a16f300be06ef5db16626efe4160c081b75bfedc6458bcfd235883ea505391b86c531903bb508edd3148bfad1f43cfd022419260b73de6e0fa3cc117773c394efb333c765830b17a1b2b42fd002ad82ba321f40ce020c3fe2c1c0b1db81ae55435178028050ffa615b0a18d2fd06533b140306fda9010c7f3d
  | 7, 0 => 0xfe971ab2f9554771f61649e1eab44034e5f2c308d43a869fc68acfd0c0a94172bc1d1430b749d50ab160e5e2b158ad0fb03b1c5fa423463077cbd18262a89ff75dbd09885d017f5144efaef63ef2c9303d084ce71957081117a485a0167ebc1d
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000f000f000f000f00000ff00ffffffffffffffffff00000000ff000000ff000000ccccccccccccccccaaaaaaaaaaaaaaaa0fff0fff0fff0fff
  | 0, 1 => 0xfff00000fff00000f0c0f0c0f0c0f0c03333333333333333fffff0f000000000ff00ff00ff00ff00f0f00000f0f00000ff00ff00f000f000f0f0f0f000000000
  | 0, 2 => 0xffff0000f0f00000fc00fc00f000f000ff00f000ff00f000f0f0f0f0f000f000f0f0f000f0f0f000ff00ff00000000000f0f0f0f0f0f0f0f00ffffff00ffffff
  | 0, 3 => 0xfffff0f0fffff0f0cc00cc00cc00cc00ffff00ffffff00ff00ff00ff00ff00ffffffff0000000000f0f0f0f0f0f0f0f0fcfcfcfcf0f0f0f00000ffff0000ffff
  | 0, 4 => 0xf0f0f0f0f0f00000f0fff0fff0fff0ff00000000ffffffffffffffff00ff00ffffccffcc00000000fcfcfcfc00000000ffffff00ffffff00ff00ff00cc00cc00
  | 0, 5 => 0xcccc0000cccc0000fffffffff0f0f0f0fff0fff0fff0fff0ffffffffcccccccccccccccc00000000ffcc0000ffcc0000ffccffccffccffcc0f000f000f000f00
  | 0, 6 => 0xffffffffffff0000c0c0c0c0c0c0c0c0ffff000000000000fcfc0000fcfc00000000ff000000ff00ffffccccffffcccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x483182055218205855cb20205441d60815115282054749408151034c205520c2051510608141443c6081510338205440c604d530b282054724808151c608115440c20405
  | 5, 0, 1 => 0x748604d5
  | 6, 0, 0 => 0x11a08171861cb89a08161072d408161210da081610b682050610f2da08161072c1351610781a081610b0c2051610b081458611f2ca08161d268608161d2682781611d68205c66c72da08161072d90816
  | 6, 0, 1 => 0x1290da08161072c204061072c206861072e708161cb486081610708145c61072e608161cb081465690768205c61e32da081610368608161070c6081610755a081610768135c610725a081610368205c6
  | 6, 0, 2 => 0x40c6081510718205c6107a5a78161cb482051610bc9a081610b68207161302dabc16b872c80816107b4608161072c604d6007486081510b0c6081610b1820586b072daac1612a2da081611d2da0816
  | 6, 0, 3 => 0x10b0da04d610b68135861172da0816
  | 7, 0, 0 => 0xd441cb68205c01072da04d60042c368205841cb68205c70042da08161848472da0817107b4b68205c41cb68204d70041cb18205ac1072da08171072da0b405c4c072da08171072da08145c41f32da08171072c368205c41cb6820587
  | 7, 0, 1 => 0x1072da20205c41cb682bc170041da08171841e92da0817b841cb68205c01072c205161072da18205c41cb6827817
  | 8, 0, 0 => 0x1072da0816
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffa807ffe00aa8f247a43c005300babff7fffffffd40080faca807fc2005d7cdbafff7fc7357fe1bdff5570db85bc3f
  | 0, 1 => 0xffca807ff200af8f2e7a73cca28324500080ffffae540080facff47fc3f0af8a007a7200facff47e43c0af8f2e500080
  | 0, 2 => 0xfffa807e7200facff47e43c0facfa47fc3c0af8f2e7a43c0af8f247a73c0facff45400805070d1858c3305357f803dff
  | 0, 3 => 0xffffae7fffcc584cd02fc370fffa8bfffe0f05300b803c0ffffff4540080af8f2e7a73ccfffffffe73cc00057f8001ff
  | 0, 4 => 0xaf8f2e7a7280afbf2ffa7fcf0000002bff7fffffffd43c8fffffffd40080ffffffd40080fffff47ffff0facff47fc3f0
  | 0, 5 => 0x5d78802ffe00fffffffe73ccffcffe7ff3fcffffffffffff5d7cdb840000fffa807ffe00ffffffffffff5040d0058030
  | 0, 6 => 0xfffffffffe800d0c0a2a734cfffa80540000fffa807ffe000005740001f0fffedbffff7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0007ffc00000f007803c00ff00fffffffffffff800000f000007f80000c6cc9076b2ac31036e094d5fff0ff87fc3f
  | 0, 1 => 0xff80007ff0000c0f087863c8f39336f894d5ffff0e000000f00ff07f83f00f8000787000f00ff07803c00f8f0e000000
  | 0, 2 => 0xfff000787000000fc07803c0f00f007f83c00f8f0e7803c00f8f007873c0f00ff0000000f070f1878c330fffff807fff
  | 0, 3 => 0xffff0e7fffcc000cc0070320fff00ffffc0f0ff00f807c0ffffff00000000f8f0e7873cc0fefcf7873cc000fff8003ff
  | 0, 4 => 0xf8f0e7870000fff0ff87fcf0000007fffffffffff807c0ffc6ff90000000fefcf000000fffff07ffff0f00ff0070320
  | 0, 5 => 0xc6000076800fffffff873ccff8ffe7ff3fcffffff876b2a0c6cc9000000fc60007fe800fc6ff97febfaf000f0078030
  | 0, 6 => 0xfffffffffc000c0c08006308fff0000000000fe0007f7800000ff00003f0fffcc97fff2a
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 54 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 54 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 54 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 54 then wireAt i else 0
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
  | 5 => 5
  | 6 => 17
  | 7 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfb83216cbf0cece57bee4a8526262eb917c139b4
  | 6, 0 => 0xed3bd728cad7f953b2138fe1a8fc36118c0b847c8b3305c98622955484fccbd1748eaaf169904ec94a6cd03a327eb8fa28910cf80f90e7c10ba05b630ae213d90342f9cf
  | 7, 0 => 0xc43bc065bde6d522ba47a1388302b3d669904ec94e31041e448b58423e51fe3b3ba45360358f846f242a74e0196926bf
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x420842006410840108210801904210032081200
  | 6, 0 => 0xc8100000142000021040000030800000210000000000003204000007080000841000000000000028400004208000006100001902000000840000000000000e100
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 51 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 51 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 24 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 24 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 9 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (15, 13), (15, 14), (30, 14), (19, 17), (19, 18), (23, 21), (85, 21), (23, 22), (30, 22), (27, 25), (27, 26), (30, 26), (30, 28), (92, 28), (31, 29), (93, 29), (67, 65), (67, 66), (71, 69), (85, 69), (71, 70), (75, 73), (75, 74), (92, 76), (79, 77), (93, 77), (79, 78), (94, 78), (83, 81), (85, 81), (83, 82), (85, 84), (92, 84), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 15, 15, 30, 19, 19, 23, 85, 23, 30, 27, 27, 30, 30, 92, 31, 93, 67, 67, 71, 85, 71, 75, 75, 92, 79, 93, 79, 94, 83, 85, 83, 85, 92, 87, 94, 92, 91, 93, 91, 94]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 13, 14, 14, 17, 18, 21, 21, 22, 22, 25, 26, 26, 28, 28, 29, 29, 65, 66, 69, 69, 70, 73, 74, 76, 77, 77, 78, 78, 81, 81, 82, 84, 84, 86, 86, 88, 89, 89, 90, 90]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe43647d8
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff0000f0f0f0f000000000f0f0f0f0ff00ff0000000000ff00ff00f0f0000000000000f0f00000cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaffffffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x34a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffea23fff00afaf9cf9e733f43f83fc1f0afaa88f9e4035975dd7efff72f77fc6fbfffffffe81000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ffc003ffe00078f9cf1e733e03f83f81f0078000f1e003193148365aa30332dc26957fffffc00000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 7 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 7 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 7 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 7 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 1 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(45, 13), (85, 21), (60, 28), (92, 28), (61, 29), (93, 29), (45, 37), (45, 41), (45, 44), (60, 44), (60, 52), (61, 53), (117, 53), (60, 56), (61, 57), (85, 69), (92, 76), (93, 77), (109, 77), (85, 81), (85, 84), (92, 84), (92, 88), (93, 89), (109, 101), (117, 101), (109, 105), (109, 108), (124, 108), (117, 113), (117, 116), (124, 116), (124, 120), (125, 121)]
def r1sG : List Nat := [45, 85, 60, 92, 61, 93, 45, 45, 45, 60, 60, 61, 117, 60, 61, 85, 92, 93, 109, 85, 85, 92, 92, 93, 109, 117, 109, 109, 124, 117, 117, 124, 124, 125]
def r2sG : List Nat := [13, 21, 28, 28, 29, 29, 37, 41, 44, 44, 52, 53, 53, 56, 57, 69, 76, 77, 77, 81, 84, 84, 88, 89, 101, 101, 105, 108, 108, 113, 116, 116, 120, 121]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [137977922391309]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 5 => 4
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x69605bf73b5f75ca314ef11a1c824c55
  | 6, 0 => 0xc3e03a50ab927ca7aa938d879edf3e568b6345508a12999173bf584e37fc57c6328aca9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808080808080808080808080808080830300000303000003030000030300000cccccccccccccccc00000000000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030300000000030303030000000008888888888888888888888888888888b0303030303030300000000000000000
  | 0, 1 => 0xcccccccccccccccc03300330033003300330033003300330c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3330000333300000000000000000000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c11111111111111111111111111111111c000c000c000c000c000c000c000c0033333333000000003333333300000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x869155836755326155432105
  | 6, 0, 0 => 0x843b156f843b16843b75683b615684b1e56843b1068431d56843b1c6843ba56
  | 7, 0, 0 => 0x843b156
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x9be7b67cff2fbfe3effffe40abf2fbfe3ee779dbff7ff047fd59be7b67cfffff902a
  | 0, 1 => 0x1bf5462189002000000003f2fb902affffffffd9061260ce779dbff7ff047fd5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc1a61ccc0301c3effffe0003e0f87c3ec731d8ef4db001f4089e3b63ccdb378000
  | 0, 1 => 0x1fffce3389c42c93218203e0f8000036cde7dfdd871270c0601c0cf7ff007fc0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 34 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 34 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 16 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 16 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 16 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 16 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 4 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

theorem low_126 : Lower dom_126 roots_126 goal_126 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x55555555555555550000000000000000, 28, 92)] (by decide +kernel) (by decide +kernel) low_62

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (15, 13), (45, 13), (15, 14), (30, 14), (19, 17), (19, 18), (23, 21), (85, 21), (23, 22), (30, 22), (27, 25), (27, 26), (30, 26), (58, 26), (30, 28), (60, 28), (92, 28), (31, 29), (61, 29), (93, 29), (35, 33), (35, 34), (39, 37), (45, 37), (39, 38), (43, 41), (45, 41), (43, 42), (58, 42), (45, 44), (60, 44), (47, 46), (62, 46), (51, 49), (51, 50), (58, 50), (60, 52), (55, 53), (61, 53), (117, 53), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57), (67, 65), (67, 66), (71, 69), (85, 69), (71, 70), (75, 73), (75, 74), (92, 76), (79, 77), (93, 77), (109, 77), (79, 78), (94, 78), (83, 81), (85, 81), (83, 82), (85, 84), (92, 84), (87, 86), (94, 86), (92, 88), (91, 89), (93, 89), (91, 90), (94, 90), (122, 90), (99, 97), (99, 98), (103, 101), (109, 101), (117, 101), (103, 102), (107, 105), (109, 105), (107, 106), (122, 106), (109, 108), (124, 108), (111, 110), (126, 110), (115, 113), (117, 113), (115, 114), (122, 114), (117, 116), (124, 116), (119, 118), (126, 118), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 15, 45, 15, 30, 19, 19, 23, 85, 23, 30, 27, 27, 30, 58, 30, 60, 92, 31, 61, 93, 35, 35, 39, 45, 39, 43, 45, 43, 58, 45, 60, 47, 62, 51, 51, 58, 60, 55, 61, 117, 55, 62, 58, 60, 59, 61, 67, 67, 71, 85, 71, 75, 75, 92, 79, 93, 109, 79, 94, 83, 85, 83, 85, 92, 87, 94, 92, 91, 93, 91, 94, 122, 99, 99, 103, 109, 117, 103, 107, 109, 107, 122, 109, 124, 111, 126, 115, 117, 115, 122, 117, 124, 119, 126, 122, 124, 123, 125]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 13, 13, 14, 14, 17, 18, 21, 21, 22, 22, 25, 26, 26, 26, 28, 28, 28, 29, 29, 29, 33, 34, 37, 37, 38, 41, 41, 42, 42, 44, 44, 46, 46, 49, 50, 50, 52, 53, 53, 53, 54, 54, 56, 56, 57, 57, 65, 66, 69, 69, 70, 73, 74, 76, 77, 77, 77, 78, 78, 81, 81, 82, 84, 84, 86, 86, 88, 89, 89, 90, 90, 90, 97, 98, 101, 101, 101, 102, 105, 105, 106, 106, 108, 108, 110, 110, 113, 113, 114, 114, 116, 116, 118, 118, 120, 120, 121, 121]
def mpG : Nat := 0xffffffffffffffffffffffffff
def pool6G : List Nat := [122524394389761]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 112
  | 7 => 637
  | 8 => 456
  | 9 => 33
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x8cf978fa8cdb9e198cc8a2378a99e74e8a8a99618a7af4278a3b499b899973838756b368828e81d28138a7b47d1a2bd37cbf41307b47349979a95a3175cb077472bb8d0071fb1f466cbc6f656c96fe996b419c2967abbc9266734dd066403ae3601bba915e5ba72b591270ca56654e8f548bc94e547b01e253b6c9e95349cc1c50ac99ed4e273c2b4d94b7174c68bc324be7ca3f4a219f00457b16b242d1a8163e6f4cd03e2596733c7aaa553c5539893ac814093869261c35aeaaf62c81572b29bf8d372964e0a22841108f26a236bb216123841bbeb81e1a29709d19f5bffe194644c41876457617f6bf5a133958aa1063ffc60fe8257f090724d204c4c750
  | 6, 1 => 0xff080f0efcde7de7fc960e63f765388cf6553b1ef603eed7f332014bf32e6ec4f3229eeeecdf0fc2eb10593eea9d7a4fe704dad0e508611de0532956dd418858dba0cceed84d46b3d46e1752d3e8567ace454b2dc9439cb4c8762acfc6e3e473c549d3c7c4eafba6c2eca9b4c1e713d8c04adf53bfed1033be40317cba746958ba61021bb9f81189b7ede1d0b5da4777b0bbdb88af792c0dab88f9a9a7d9fea1a6ff2d2ba29459ad9e03861d9c2076fd94df19ca9476ea13915a94a68f36f282
  | 7, 0 => 0x19f6988819dea58d190ee44f19011df918386f321827dd8517f6a3ad17f369151776e90c171520fb16db87d5166030cc1648597a15568145152fb4ee1520f49f146ac20b14528ecc13735835133c9b7e12c994d31217d218115a02a61129b4bb1063ffc6105b50d90f7256480f65d64a0eccf1400e150fb00d1cb5990cd661dd0cd582ae0c7135af0bfe39940bfe21200b7c04c20af3449f0ae7b09c0a35e04f0a15f3e709ec8617097f32020975d7d208ec678308b20ca80863fbfc08397a7d073a9fcc06702c4b064729a4064302cb05bbb0bd05b16ddb0562d82e04e8aa13045ad59203f15785037872b202f6ee5302a8b1740203915201c0a2e700f4df22
  | 7, 1 => 0x362339d5361b784d35c7f319356f47ae3541a3b034bf5296349c32e33437b00233a2557d335a973e328181fc32420eb3314a67ef304ff906303a7b702fa1bc442f91b0f82f45eb3b2ea2529b2dcb302e2cd3970b2cc663a72c5edd722c0bc31d2bc41b672b8f499a2aaf75172a76b21f29e7786d2977411829410d6e29019fa529018c1128e7344628c747de28ab0abf2763609f26d813852650a4c825b8ea7e258e4f992582805424f4c5d3249ed59223f4142323bc22c3233bb58923305485231151c222f4070f21b0ac8821ae80c321833ea120761201202586ca1fc761ff1f5c86281ebb6f221e853d0e1c1b4f211bf5e1041be51b771b56186d1ae86990
  | 7, 2 => 0x50145d9c500991ba4fdeef984fd735c54deb8f024dacb3844d9f7b7d4d8676594d706c1e4cbe08404c68bc324c63eec04b96cca04b8b7beb4ac9823c4abd17144a4e736549dd75b7483e998a4831d79c481e3e98463c97784537fad14490c7e9446036eb4433d44b42b00e4f42632043424d1e51422a4e42420d3704418fb1e941736a6941597799407c8821406ff8b63fdd73f33fdd1e233f66c3a93e4b1ee13dbcd7213d6d90453d57ec1e3cdba6723cabcc2d3bfe44923bdd40a63b3b6be53b1b967c3b1276123a5d83a83a4e22753a22559e39db9451395d73d239529d45390aed183816df63380b670e37a3f6a83720881d367e3a473643263d36412658
  | 7, 3 => 0x6c3955c36be95e2c6bdbbe3f6b7def1f6b47c2456b22b0a36aa947506a9f48b86a5d6d8d68afb55267fb20c567938b9067864cbb66cf928f64e4a61b647e4f7463fc04fc63d279b56341eb6462f9466b62e9a1cf62822e5961b8fef36101f15c60d8fb895feac0205fbd65735f9523c05ec75ceb5d81b6995d3e28165bf3cfaa5be9bf4c5bcfa0de5b9ac02b5b12130b5b0829275af6fac459b2f5d359485807593f69f95819090b580087c357d99d44577ac04257500c3f5719d8955717cb6356fee7b255e5f96d549072755428944e53fa6de353e84be753e2c52953be1ef953ba0d83533f520a52eae2e9520526955194edea518fc6425143c95d512e1e7d
  | 7, 4 => 0x81ba4da881ab1ba0816145a280b0623380980f6f7f4c97f87f496bc37f480f877e738c597e0d3a0f7dd0fff87dc6b32f7d98ab6a7d65569f7d58310d7cf9b6de7c2c008d7b92d59079fa29a779e783ce7959983a795538f8793f96427911f3f07907e91678a24d6377d0a064773e988976e5fd037601603675eb62dc75dbf219758df98c7570a5497480cfe87473effc742b848673fad5ba73a42ebe7334eee97318b350726872ec725cb801721c273a7205036b71f0a6017125419470dab2b3707bda92705ddad5705a60a26fc758ec6fc74e8e6f33a72b6f0705b46eb8d1a76e7d88a06e295eb96e1175c96de910696db63f1a6d416b106cc268496c8a5b1b
  | 7, 5 => 0x9c8253ef9c39a28a9bc40be19b0bf0669b02a3d699c385089982f66d993a6305991a769d98825a8997332a1497047a5c962e593b94b7a00d949cb6d3940b710d93c53f1393ab894c93646bf0934735ce934384e79306621792ee7fad92ac29d29248a43491c3573891b13f58916e5c35913362cd9125cd82911ab68b90faa97290f1ec0990e9361a8fa5c91d8e112fb38df3f5888deb1aab8c6793118bc699bc8b4ec28a8b3079048b21f01588f87a66885af1e18835811587b53e8387a8d570875cc5a7875bae1687501d518653e30285aee6eb84b65c8784a5bd8b8496e31e848f91948395fa12835d522d83289b24831cc39283134f6282f22bd481dcc1df
  | 7, 6 => 0xb6ac7acfb58c4533b55bb435b487030ab1c24a7fb15d7dc9b11cd10cb0e4f8c7b0a26912b07dc9feb06b73f1b0121dedafd126deafb58d06afa095e0af5c0aa0af209550ae536968ae1cc239adecca88adc0bf04ad25631facb3c95eac9d4b7eaba17a17aafa63baaa3beeb7aa0b4670a9efa2cfa9de45e6a9ad68a9a999d69aa961c74fa8984b13a88549cea86f5cd3a852ecffa7a34756a783613da77c7965a619a3b1a5d20994a5ce3948a5131d6fa454e127a450281ba4257755a39c8929a376b3f9a2d4b0bba29e7d11a20951b7a1f8a8caa1e61a0aa1c4a359a178475ca133486ea0801229a00816c69ef5815a9ebf4db09d1992669cbca1149cbc9822
  | 7, 7 => 0xd2a0df49d23315a7d17678aed1203baad090a10ad04f8df4cfe10574cfd173f1cfa4cb5dcee2fdd9cee1f6a9cecd8243ce59e5b8ce2a00c4ce0d0bd6cded8847cdd53e1bcd8a3fd3cd88a925cd446402ccfe52ceccf20270cc79a02fcc6544b9cbe02928cb02c748caed35e5cad582b5c952a32ec8ccde9fc8bc9a67c8a7995ec861f688c81d73e1c7adb006c74f970ac7277c25c639282cc622d848c3af2c23c2906b34c22b4c18c1ef4465c18604b2c1609695c04eeaa5c047c27ec038cd43c01e00cebfc77b96bf2e94b3becab730beb96fc0be642babbda6d551bd816734bd39ea6bbc7fd68cbb70eca8ba94c3b2b8a0a72bb86d6c26b840ab8db82b3bc2
  | 7, 8 => 0xed88f429ed4b5bdbeca7257eec951fcaeba35667eb10593eeaf3ab7dea9f905bea653816ea3b138cea2a57a9e9e49872e9e3cda9e7e61875e6fcdd80e69c1567e6036a68e5f53b92e5b57f4be58bbf71e575d4bfe52a800ee514bc35e4d3fea7e4a1cf69e485ba91e3fe676ce3d20e2be2465c03e243d4c0e168fa23e141bf2be0466f40e0277a65de7c2da1de672ca2ddf1c139ddbde593dda77ca8dcf96077dc9f5b07dc3e8f5edb5596eadb4c28afdb2d59dedae8fa02daa84752d9788f89d969bdaed8c02ba6d85bfd9ed802c73ed7b7110dd79a6020d722c14ed6dfc7f3d6985167d6188c5ed5723b89d4e71ac7d46da0e1d40d082cd3e51f19d2d5ee1f
  | 7, 9 => 0xfff26507fedaab08fe93e255fe8794c3fe042ddcfcbac1d0fc699d43fc5978d2fbd8e81ffbaa49f4fb763187fb3a3182fb2b72e3fa7ade33fa6b5027fa0eb0fff9ff19d6f9deadd5f95044caf8ff485ef8aa079bf88a6de2f87c35dcf7aedcd5f778a92bf75b0221f7103f38f6a5a9c6f6955893f5e18264f5a13ad5f574474bf4dc82a0f4cad83af49e48d2f458cf77f417d57ff3e928d1f3d87f7ff3d57e77f3c659aff35013a3f3412ecff33ec79ef2ec0243f2967310f2840f3ff1fdc921f19517eaf17aa4aaf0a2ede2f09c7637f0980234efe61c80ee9db122ee936416ee5d2287ee587d50ee42a838edd6913fed97d746
  | 8, 0 => 0x211ed8781f598dcd1ec5cdd51dedaf2f1d62658a1d29cf891cb620801b7a5e6c1b5837d81b23c1681afe2ed51a97e4a01a69146e1a1f54ee1a05425419cec22119adf713194af0fa19056fde18d249fc180f4c4a177b98cd168f19c1159d845c14e4c6381464369913d5d6711365c6e613172ba712afea60128e6dbe12034bf411aa665d10fb98ac100673930fd78a7a0e0815b50d82bce40d552f9b0c5d09e50b0609310ab35a530a7b81a90a1fa6d609de22d109d68ccf09bf261d08e88cc907601098072f7f9a050fba7704cc466d04c063540442b31803b7b653039fa6b5030b9f2e02c61e3b029f3d0301dbcf08012c95250028e6e600274461002734cd
  | 8, 1 => 0x462c9adc45ec0c4145e81771455463f4455186bb454ab35b44df8fea44a1f9124273a13c426fb33d426ce2424210a9cf416b83fa40fbaa5140bb73743f3c68383ed463d33d5b38783c82caf53c1a0eb13c0edef13b7a38d33b6409d33ac24054394fb8b4392c4c5d38d0a8e5379bce5137839df336c157f03688c7973517af453415ef4933c6600132a511943255c9aa321af59831e4c1ee316461b030f8a76830f503c12fa0f73f2f91b0f82ee480802e5ad0f42e1d54c32c07c3d52b7606152b1fd4852a8b9da72a2fc9032a134ad929cf964b299e18fb2946da27292cd5a028c93b4a27c50665263c19f425b8ea7e258b089324582c8422a83ace22646c6f
  | 8, 2 => 0x65b7cff065a3f96a6589e6d0657e3cb1650b7181648b31c7646192be63c0dad362d21179623d59bb61c4ca0961aab76f615fcb7160de9ed7602335375fe8db155faa0f485f42f66a5ec4e5225df314645dd1ec855d5d45e55ccd19515c99a7b05c09abb45be9bf4c5abc8ed05ab1743c5a2a1e4758d9d41757897d1856f6dacc56e4d51856cab362562090c756167e7d55cccda355b56957559dd18c54faa4b653af9a6d536d36bc52d9dbb352c7434051e8ca484fb656414f7001984f3dc68f4f23b3f54f0792e54ea4dd984d0926484c976bcf4c197ce34b7de2204a46c8134982a83a48c49ed048812873479eb2bf4775063a4747e7a8465b3de5462e36a1
  | 8, 3 => 0x831e33548245fc6c81a96b4a80ce378f80761e008059a2527fdacc907e66cd0b7e29b6107c6652a27be06ce07ba151157b71e4607b4b0c7d7a73dcc57a72d5957a4a86af79eed83c79eac4a4796de2c777564bb97703944876104223757c98e97506df3b7433b9e773f2d57473effae773c806ee739aba4d737e3fee72b85b11723112c271246430709007b36fe334a96def1a866ddf9bf86dc9ac696dbc2b046ce1db266ccba2d86c7230226c6fb5386c3fb0cc6c21c35c6c0355d96be59fe46bdfc9916bc50eb06ba28d866b6945db6aad1ab569a020e968e8ec6068cac957686b79bd67fd978d67f4ec4c67c3833566f4c00466a00faf66849277661c891c
  | 8, 4 => 0xa5fc1e2aa5131d6fa443ceb6a3bc95ada2dc573ea2059931a1dd5d1fa1227608a0580e3aa02f27be9fe86e8d9fdffdca9fa8003b9f665d639eb37de09e6b37349d7dd3be9d5b548d9d4346a79af4a6149ac5a49b9a6fb1559a24df7599f209fd98a02c33988a940b984cf6ba971b78fa971576b396bfd52d95f617029575775e9415222e924c0e4491b13f58916cbbed90bb5efa9016997d8f7e85b78eaf71d78eab66738dd20ff78d8d8c8c8cf9d90f8c18df7f8bfe1f158bf9ac1f8b313f378af104c38abc432d8a80765f8a59084f891d8b73890870db86c9d4be8679d8ee8655e290863e8dca863dcb3485096e7584be5e83848e733984554d6183f95bee
  | 8, 5 => 0xcf23b8d0cecd8243cbed43b8cb9ed109cb56f0a8cb0a7545caea6e3dc7bf2e41c78ef939c6d9260ec647bb61c577fa23c423cc4ac3c94e1ec397ce49c35c2706c31a71ffc267a10bc1c7c6d9c0b1d38bc01f313fbffa6377bf8a0a7fbf153675bf043721be91cc00be9151c1be3cff8dbc61b383bbec2fc5bb73ec4ebaf6b536ba7e2584ba6412eaba5dd02cb969bc70b917cd8fb91526ddb806f20db6b87180b6ad522db5f3d32ab4cd11d0b4a29fe5b38bd90ab36f1e86b3294770b07988ffafe6373aafb0ccd5afa9f389af22ab5cadb40031ac0707d9ab8343f3aaab0016a9950cc8a923d7a4a9167427a8d2b317a82ec5e4a7a34756a77df1eca6132c8f
  | 8, 6 => 0xfaea3f8cf9c60edff9305a69f7705476f6ba45b7f65a6128f5fca222f589f083f4a87c20f2d80fa1f1551f9cf0fd7c3cf0c94cbfefced22eef56e089ee9ef714ee936416ee40ed3becbf1979ec4689c7ec2c772dec02065ceb9a0147eb6e52dfe9c11186e9b0e5b2e98d012ee955a311e90c618ae8509b6ce7ab06f8e71fe221e68b6b72e646e807e60659a2e5b3348ae4ee52bee48b24f7e47ff537e39c45fae1b418c1df632782df333469df3041e7deea97d0ded08536de19c3cddcdb46dbd980a4dad92f797bd8bf007fd8a058a1d83ae811d744e4e4d7202886d5785759d4e71ac7d3d4e951d303e22ad170931fd0a58c92d0a04b2ccfa4cb5dcf7e006a
  | 8, 7 => 0xfff93da4ff42f187fcfc83f7fcb2d280fc481500fbdf11d5fbb7c077fb8c9ad2
  | 9, 0 => 0xf7e6f7f4f4ea3e47f1b3c92fddcd7784cbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eac905a35a11191f485e9baae7be7163e6bf320536aa615615c4f4d0e4d8b8bdc475dbbe84328eb013e1a552c3dd5d1c13d421e4436c21e2330be63352eaf12402a92cbe4227957f712859ef0120d0f3e11f2fca40c51f0e90542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfffff0f000000000fffff0f000000000ffffffffffffffffccccccccccccccccff00ff00ff00ff00ff00ff00ff00ff00ff00f00000000000ff00f00000000000f0f00000f0f00000f0f00000f0f00000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000ffff0000ffff00000ff00ff00ff00ff00ff00ff00ff00ff0ffffffff00000000ffffffff00000000ff00f000ff00f000ff00f000ff00f000fff00000f0f00000fff00000f0f00000ff00ff0000000000ff00ff0000000000f000f000f000f000f000f000f000f000
  | 0, 2 => 0xffff0000ffff0000ffff0000fffff0a0a0a0f0a0a0a0f0a0a0a0f0a0a0a0ffccffcc00000000ffccffcc00000000ffaa0000ffaa0000ffaa0000ffaa00000f0fffff0f0fffff0f0fffff0f0ffffffff00000fff00000fff00000fff0000000000000ffffffff00000000ffffffffff00ff0000ff00ffff00ff0000ff00ff
  | 0, 3 => 0xffff0000f0f00000ffff0000f0f00000ff00ff00f000f000ff00ff00f000f000f0f0f0f000000000f0f0f0f000000000ff00f000ff000000ff00f000ff000000ff000000ff000000ff000000ff000000f0f0f000f0f0f000f0f0f000f0f0f00055555555555555555555555555555555f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0
  | 0, 4 => 0xf0f0f0f0f0f0f0f0f0c0f0c0c0c0c0c0fff0f0f000000000fff0f0f000000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c000ff00ffffffffff00ff00ffffffffffcc88cc88cc88cc88cc88cc88cc88cc8833333333333333333333333333333333ffffffff00000000fcfcfcfc00000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0
  | 0, 5 => 0xff0fff00ff0fff00ff0fff00ff0fff00ff00ff00ff00ff00ff00ff00ff00fffcfcccccfcfcccccfcfcccccfcfcccccffff0000ffff0000cccc0000cccc0000ffaaffaaffaaffaacc88cc88cc88cc88fff0fff0fff0fff0ccc0ccc0ccc0ccc00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 0, 6 => 0xffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0ffffffff00000000cccccccc00000000ffff0000ffff0000ff000000000000000000ffff0f0fffff0000ffff0f0ffffff00ff00ff00ff00ff00ff00ff00ff00f
  | 0, 7 => 0xaaaaaa88aaaaaa88aaaaaa88aaaaaa88faaaaaaafaaaaaaafaaaaaaafaaaaaaaf0f0f0f0f0f0f0f0f000f00000000000000fffff000fffff000fffff000fffffffffff0000000000ffffff0000000000fcfcfcfcccccccccfcfcfcfcccccccccf0f0f000f0f00000f0f0f000f0f000000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f
  | 0, 8 => 0xffffaaaa00000000ffffaaaa00000000ffffffffffffffffff00ff0000000000ffff0000ffaa0000ffff0000ffaa000000ffffff00ffffff00ffffff00fffffffff0fff000000000fff0fff000000000ff00f000f000f000ff00f000f000f000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff
  | 0, 9 => 0xf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a00055ffff0055ffff0055ffff0055ffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffff0000ffff0000ffcc0000cccc0000fcfcfcfc00000000fcfcfcfc00000000f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ff00ff00ff00ff00cc00cc00cc00cc00
  | 0, 10 => 0xff0000ffff0000ffff0000ffff0000ff0f0ff0f00f0ff0f00f0ff0f00f0ff0f0fffff00000000000fffff00000000000f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c000ffff0000ffff0000ffff0000ffff00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0ffff0000ffff0000ff000000cc000000fcfc0000fcfc0000fcfc0000fcfc0000
  | 0, 11 => 0xff000000ff000000ff000000ff0000fffffffff0f0f0f0ccccccccc0c0c0c0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ff00aa00ff00aa00ff00aa00ff00aa0000000f0fffffffff00000f0ffffffffff0f0f0f0f0f0f0f0f000f000c000c0000fff0fff0fff0fff0fff0fff0fff0fffff00ff00ff00ff00fc00fc00fc00fc00
  | 0, 12 => 0xfff0fff0fff0fff0fff0fff0fff0fff0ffffffffffffffff0f0fffff0f0ffffffc00fc00fc00fc00fc00fc00fc00fc00ffffffff00f000f0ffffffff00f000f0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfccccc8888cccc8888cccc8888cccc8888ff0fff0f00000000ff0fff0f00000000ffff00ffffff00ffffff00ffffff00ff
  | 0, 13 => 0xf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffff00ffffff00ffffff00ffffff0000000000ffccffcc00000000ffccffccffffffff00ff00ffffffffff00ff00ffffffffffffffffff0f0f00000f0f0000ffffffff00330033ffffffff00330033f0f0f0f0f0f0f000f0f0f0f0f0f0f000ffffffffffffffff0f0f0f0f0f0f0f0f
  | 0, 14 => 0xf0f0f0f0f0f0f0f00000f0f00000f0f0ff00ff0fff00ff0fff00ff0fff00ff0ffffffffff0f00000fffffffff0f00000ffaaffaa00000000ffaaffaa00000000f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffffffffffffffff000000000000ffffffaaffaaffaaffaaffaaffaaffaaffaa
  | 0, 15 => 0xf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffffffffffffff0000ffff0000fffffffff0f0f0f0f0f0fffff0f0f0f0f0f0ffff0000fafa0000ffff0000fafa0000fffffffff0f0f0f0fffffffff0f0f0f0ff0fff0fff0fff0fff0fff0fff0fff0f
  | 1, 0 => 0xfff0ff00fff0ff00fff0ff00fff0ff00ffffffffff00ff00ffffffffff00ff00f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a000000000ff00ff0000000000ff00ff0000ff00ff00ffffff00ff00ff00fffffffe00fe00fe00fe00fe00fe00fe00fe00ffffffffffff0000ffffffffffff000000000000fcfcfcfc00000000fcfcfcfc
  | 1, 1 => 0xf0f0f0f0f0f00000f0f0f0f0f0f000000ff00f000ff00f000ff00f000ff00f0ff00fa00ff00fa00ff00fa00ff00fa00ff00ffff00000000ff00ffff00000000ffffffffffffffffffccffcccccccccc0000ffaa0000ffaa0000ffaa0000ffaaffffffffffff0000cccccccccccc0000000000000000000000ff00ffffffffff
  | 1, 2 => 0xffff000000000000ffff00000000ffff0000fff00000ffff0000fff00000ffffffffffffffff0f000f000f000f000000fcfc0000fcfc0000fcfc0000fcfc00000000000000003333333333333333ffff0000ffff0f0fffff0000ffff0f0f00ff00ff0fff0fff00ff00ff0fff0fffff00ff00ff00ffffff00ff00ff00ffff
  | 1, 3 => 0x3030303030303030ff00ff00ff00f000ff00ff00ff00f000ffffffffffffffffccccffffccccffffff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff000f000f000f000fffffffffffffffffff00ff00cc00cc00ffffffff0000ffffffffffff0000ffff
  | 1, 4 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaafffff0f0fffff0f0fffff0f0fffff0f0fffc0000fffc0000fffc0000fffc000000fc00fc00fc00fc00fc00fc00fc00fcffff0000ffff0000fcfc0000fcfc0000ff00ff00fc00fc00ff00ff00fc00fc00ffffffffffffffffffccffccffccffccffee0000ffee0000ffee0000ffee0000
  | 1, 5 => 0xfffff000fffff000fffff000fffff000ffff0000ffff0000ffff0000cccc0000ffff0055ffff0055ffff0055ffff00550303ffff0303ffff0303ffff0303ffffffffff00ffff0000ffffff00ffff00000f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5fffffffff000f000fffffffff000f000fffffffccffffffccffffffccffffffcc
  | 1, 6 => 0xfff0fff000000000fff0fff0ffffffff00000000ffccffcc00000000ff00ff55ff00ff55ff00ff55ff00ff55ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0af0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffff03030303ffffffff03030303
  | 1, 7 => 0xffffffffffffffff0f0f0f0f00000000ffffffffff000000ffffffffff00000000000f0f00000f0f00000f0f00000f0f0000ffff0000ffff3333ffff3333fffffaaafaaafaaafaaafaaafaaafaaafaaa0f0f0f000f0f0f000f0f0f000f0f0f0000ff00aa00ff00aa00ff00aa00ff00aaf0f00000f0f00000c0c00000c0c00000
  | 1, 8 => 0xffffffffffffffff000000ff000000ffffffffff000000ffffffffff000000ffffff0303ffff0303ffff0303ffff0303ff00ee00ff00ee00ff00ee00ff00ee00ffffffffffffffff0505050505050505333322223333222233332222333322220000fff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f0
  | 1, 9 => 0xfffff0f0fffff0f0ccccc0c0ccccc0c0ffffffffccccccccffffffffccccccccffffffff00ff0000ffffffff00ff0000ffffffffffffffffffffffffccccccccf0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffffffffffffffccccffffcccc33223322332233223322332233223322fff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 1, 10 => 0xffffccccffffccccffffccccffffccccf0f0f0f0f0f0fffff0f0f0f0f0f0ffff00000000000000003333000033330000ffff0000fcfc0000ffff0000fcfc0000fc00fc0000000000fc00fc0000000000000000000f0f0f0f000000000f0f0f0fff00fc00ff00fc00ff00fc00ff00fc00f0f0e0e0f0f0e0e0f0f0e0e0f0f0e0e0
  | 1, 11 => 0xffff0000ffff00000f0f00000f0f000000ff00ff00f000f000ff00ff00f000f0fffff0f0ffff0000fffff0f0ffff0000fafafafafafafafac8c8c8c8c8c8c8c8ffffffffffffffff0000f0f00000f0f0fffa0000fffa0000fffa0000fffa0000ffffffffffffffff000000000f0f0f0fffff0000ff000000ffff0000ff000000
  | 1, 12 => 0xccccddddccccddddccccddddccccdddd000000ff000000ff000000ff000000ffffff000fffff000fffff000fffff000fffccffccffccffccffccffccffccffccffffffffffffffff0000ff000000ff00ff00ff00ff00ff00ff00ff00cc00cc00ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000
  | 1, 13 => 0xffffffffffffffff0055005500550055fefe0000fefe0000fefe0000fefe0000ffffff00ffffff00cccccc00cccccc00ffffaaaaffffaaaacccc8888cccc8888fff0fff0f0f0f0f0fff0fff0f0f0f0f000000000ffffff0000000000ffffff0000000000ffaaffaa00000000ffaaffaaffffffff00005555ffffffff00005555
  | 1, 14 => 0xf000f000f000f000f000f000f000f00ffffffff00000f0fffffffff00000f0fffffaaaaffffaaaaffffaaaaffffaaaaffffffffffffffff00000f0f00000f0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000ffffffffffffffff0000ffff00000000000f000f000f000f000f000f000f000f
  | 1, 15 => 0xff00ff00ff000000ff00ff00ff0000ffff0000ffff0000ffcc0000ffcc0000ccddccddccddccddccddccddccddccdd00550055005500550055005500550055f0000000f0000000f0000000f0000000ffffffffffaaffaaffffffffffaaffaaffffffffffffffff0000555500005555ff00ff00ff00aa00ff00ff00ff00aa00
  | 2, 0 => 0xffffffff00550055ffffffff00550055ff00ff00f0000000ff00ff00f0000000fffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00ffababababababababababababababababff00ff00ff00cc00ff00ff00ff00cc005454545454545454545454545454545400000000ffffaaaa00000000ffffaaaa
  | 2, 1 => 0xffffffffffffffff0000333300003333fffffffffffffffffcfcfcfcfcfcfcfc03ff03ff03ff03ff03ff03ff03ff03ff00ff55ff00ff55ff00ff55ff00ff55ff00ff00ff0000000000ff00ff00000000ffffffffffffffff0303030303030303aaffaaffaaffaaffaaffaaffaaffaaffff00ff00fa00fa00ff00ff00fa00fa00
  | 2, 2 => 0xf0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a00f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3fff00ff00ff0fff0fff00ff00ff0fff0ffa00fa00fa00fa00fa00fa00fa00fa00ff03ff03ff03ff03ff03ff03ff03ff03f0f0f0f0f000f000f0f0f0f0f000f000ff00aa0000000000ff00aa00000000000f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
  | 2, 3 => 0xfafafafafafafafafafafafafafafafaf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a000003333000033330000333300003333aaaaffffaaaaffffaaaaffffaaaafffffafafafaaaaaaaaafafafafaaaaaaaaa000000000000ffff000000000000fffff0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f500000000fffff0f000000000fffff0f0
  | 2, 4 => 0x555555550000000055555555eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffeeeeeeeeffffffffeeeeeeeeafafafafafafafafafafafafafafafaffffcfffcfffcfffcfffcfffcfffcfffcffffffffaaaaaaaaffffffffaaaaaaaafcccfcccfcccfcccfcccfcccfcccfccce0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0
  | 2, 5 => 0xffeeffeeffeeffeeffeeffeeffeeffee00000000ffff000000000000ffff0000ffffffffffffffffeeeeeeeeeeeeeeeeffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaa00000000333333330000000033333333ffffccccccccccccffffccccccccccccf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
  | 2, 6 => 0x5050505050505050505050505050505fefefefefefefefefefefefefefefefeffaaffaaaaaaaaaaffaaffaaaaaaaaaaeeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffcccfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffffffffff0fff0fffffffffff0fff0f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0
  | 2, 7 => 0xee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa03030303030303030303030303030303ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cccc0000ffff0000cccc0000ccffccffccffccffccffccffccffccffccccffffccccffffccccffffccccffff
  | 2, 8 => 0x5555000055550000555500005555ffff0000aaaa0000ffff0000aaaa0000fffffafafffffafafffffafafffffafafafa0000fafa0000fafa0000fafa0000fffffffffafafafafffffffffafafafaff00ff00aa00aa00ff00ff00aa00aa0000330033003300330033003300330033fffffcfcfffffcfcfffffcfcfffffcfc
  | 2, 9 => 0xffccffccccccccccffccffccccccccccfff0fff0ff00ff00fff0fff0ff00ff00ffffff00ff00ff00ffffff00ff00ff0011111111111111111111111111111111fffffff0fffffff0fffffff0fffffff000000000f0f0f0f000000000f0f0f0f0ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffff00ffffffffffffff00
  | 2, 10 => 0xfffffffffffff0f0fffffffffffff0f0fafaaaaafafaaaaafafaaaaafafaaaaaffcc0000ffcc0000ffcc0000ffcc0000fffafffafffafffafffafffafffafffafffffffffcfcfcfcfffffffffcfcfcfcffffeeeeffffeeeeffffeeeeffffeeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x60700602008018180b01004260060606c34020c8018240904008020060486004010b80181c090b008020060a8501e020080180e050100426006090200401088018180b0181804016070401e02008018180e010041a0060602c0602008018140904008020060381406060100580a040180802006
  | 6, 0, 1 => 0x38140601110018180e04008540160602c06020c8018181204008020060a02404011480181c0514008020060701412270100584c0501808020060f8144a020080180e0501808320060706004011200181c090c08c020060606c34011100181c0510808400160602810020080183e1e0e80802006
  | 6, 0, 2 => 0xf8143a060100580e0b01808020060a03c040112001828090788c02006060380a27010058121b07808580160486c640f0100580a1d01004620060602c060111001828090c008020060603860020080181803010045e0060380c040117001818120401804016060145a0f1600581c090780856016
  | 6, 0, 3 => 0x60148202008018800507808020061b8146a06010058181b078087e006070247c0f0100181c09040f4040160602004011e0018181204008320061d86c34020080183e051d008020060486c72020080181c0901004700061b8d86a020080181c090c0180401607014680219805816040180802006
  | 6, 0, 4 => 0xf8143a01110018181b01004980060d868040108801896050483c040160f8149402008018180e24808900160a0241e060100583e050e808320060606c72020080188e05078085801607118121801005818120400444006228241e02008018181a010048800621848100200801818420180802006
  | 6, 0, 5 => 0x612c0a0f0100586e35010045c0061b8146a01110018181b2a008020060a118120f010058180f01004a600606014a40216005818052883c040160486c3402008018125004008020060702430011100186e051a80832006070249e02008018120f010049c0060f87404011700186e05010049a006
  | 6, 0, 6 => 0x70143a022f00581c0904008ba006061701e021600580a0301004b6006070241002100058180e02968040160604804012c8018280907804440060606c3406010058180e2c008400160606c3402008018120b01808020060615c1e02008018180501004ac0062a814060200801816030100422006
  | 7, 0, 0 => 0x7014120f1180400e0c0719c100111001c180e0283c04013338301c650100452007238380a520100400e64070141e0200801c180e02808024d00383812630400802007060386c02008a400e0c071701e0601005c1c052503c04190038301c053100452007038380a0f0106400e0e30814040114801c186007808025f0038000e050180802006
  | 7, 0, 1 => 0x60380a350106400e0e0283c040136801cd80e0283c0419003830ca0f010042e007060380a0f1e80802e0c070140401149adc3e050787404010038300a01110a42e007060d81e020085c00e0c0a014300200801cd40e0283c04010038301c053480802007070141e02009a022e0c0283cc4010b801c1c1507808022e0038ec1c050781804017
  | 7, 0, 2 => 0x6038e602009c800e0e0283c042c00845c1c090786004010038300a1b0780858017029401e020084400e0c0702c1e020c801c1c0523024040114b8301c0507808027170003016030100400c0e0483c040122001c1c05078180401123838121b0100452007071c0120f0088800e0c01004522e0b801c180e029bc04010039b8761b0780802007
  | 7, 0, 3 => 0x61b81e020091000e0e2503c040117001c0e0e07808022e003830dc1b0100452007071e01202008a400e0c0a0141e2300801c180e0283c04013bb8301c760780802007060380a520088800e05230241e020085dcea0e0287404010038380a020c8a42200707014120f01004d0e740a0141e0200801c0e0e0283c0222003824360f010042e007
  | 7, 0, 4 => 0x6014fc02009f400e0e0283c04013e045c180e02808326814b8380a090780858017061ec0a030100400e0e02824640f01005c0a092803c04010038301c050108002297060380a350088800e0c3d0141e0200801cd80e0283c02220038141e020c85c220073c8143a020085c00e140283c040108801c180e29008022e0038301c0f010045e007
  | 7, 0, 5 => 0x408dc6c0f0100400e0e02804442908801c1c360780802110038301c050100470007070141e620084400e0c07014300601005c180e02808ba290038301c1e0780802007070141e0200a0000e0c0283c04200085dc6e05078d404010038301c0b0780444007060380a7f0100400e0e02824041914801c180e1a808022e0038300a0f0180858017
  | 7, 0, 6 => 0x70141e0200a1000e0c07048100200801c0a0f008882e110038301c1e0781804017060381e0200a0c00e0e01004522e08801c180e4103c04010038300a0f011742e0070607c0a0f0106400e0e04820040114801c1c650780802110039b01c0f03008022e7070241e020096400e050483c04190b801c28050483c04010038ec1c1b0780802007
  | 7, 0, 7 => 0x70d8120f0100400e0c070147c0f01001c1c153803c04010038301c05078091201707014120f0100510e0e028241e6200801c18870d83c04010038301c0500888d0297430381202008a400e0c070150a0200801c1e02008b82e11003838e80507818040170483c10020085c00e0e028241e02009f1c1c1b0780802240039e41c1e0e80802007
  | 7, 0, 8 => 0x460141e020085c00e0e45814120f01005c180e04860040100383816040780802007070240401148b800e47071701e0200801d0c090780802170038300a0f0100514007408dc0a0f0300802e0c070080268148b9c1c093283c04010038380a0f0300802847060380a460100452e070702c1e0200801c1c050480444290038300a0f0198802007
  | 7, 0, 9 => 0x60141e020c9f02ee3b07014340200801c180e0780802910038308a0507808020070483c04011705c00e0c281941e0200801c180e4803c04010038303e050780444007060380a0200a3c00e6e0d83c040108801c760e0283c04190038300a460780802177060381e0200a3800e050483c02220b801c180e4683c04010038380a091c80802007
  | 7, 0, 10 => 0x238380a02008a400e980283c04014b801c18960283c04010038301c050780802957060141e0200a4c2ee0c07014640f01005c18050780802940038380a0f0106448007060381e19110b800e0e0283c042000845c121b0780c04010038301c050100526297062480a0f0100400e0c0f83c040117001c1c1e0787404010039e41c051280802007
  | 7, 0, 11 => 0x60480a02008a400e470283c04010b801c760e0283c02220039d46e050780802007060393c0f0100400e0c070141e9d01005c1c094e03c04010038383e050e80802007060380a0f4d80802e0c070141e0200a69c000c0902004010030381e08010044800706038b80f0088800e0c07015320f01005cdc090d83c04010038380a0f0117422007
  | 7, 0, 12 => 0x218141e020085c00ea60280c040108801c18a50283c04010038301c0f0100548007060141e01111f02ee0c02a8c1e0601005c180e5103c04010038ec1c0f010045c00706038840f0100400e0c0286804010b801c180e5083c044800b83140050780802007060380a060106452e0e028241e0210005c1c430280802290038301c0507808029f7
  | 7, 0, 13 => 0x60386c0f0100400e0c0283c040156001d56090d83c04010038301c051683c0c017060380a0f0100510e0e07808022417001c180e0280802aa0039901c0f010045c007548380a0f0100400e0e028241e022e801c18a80d83c04010038301e02008b8f81770729c120f0100400e0c0283c0c020c85dc18140283c0c0200b8380a0f0088848007
  | 7, 0, 14 => 0x60386c0f0300802eb0070141e0200801d4c050480c04010038540a0f010042e007060383c0f0106400e0c070141e02009adc18af0280c04010038301c051c808020070603916050780802e0c029401e022e801c180e2e14804010039b01c0f010645c007062b80a0f0300802e0c0719c04012c801c1c150280802290038315a050780802007
  | 7, 0, 15 => 0x62bc360f0100400e0e5b0141e0601005c180e0293c04010038300a0f010049c007060396a0f0100400e0a028241e0200801c001f02874040100303028090780802007062d01e0200acc00e0c07014040159001c180e0300802291738386e051a80802007071c01202008a400e0e0283c040149845c18670400802170038301c055880802007
  | 7, 1, 0 => 0x6014a0080100400e0c0f814c60200801c180e0280802ba003838f0090780802007060381e0200ae400e0e3a03c100200801c1c090d83c0c0200b8380a4a0100452007060380a180088800e811b8141e020c801c180e0283c04b800b81c1c0501004520070603c0c02008b82ee700483c04010b801c1c050780832840038380a0f010056e007
  | 7, 1, 1 => 0x5f038120f0100400e0c070781e0111001c2405078080211003814940f010042e00707014120f0100526e0c07014040126001c0e050780802170038001c090c0080200606014060200af400e0c070141e0200af1c180e0c008022e0039b01c0f008885c007060381e081180400e0e02868040108801c1c095d83c04010038300a1b0d00802007
  | 7, 1, 2 => 0x6038ca030100400e0c073101e0200801c1c70048600401003838e8050780444007060380a0f0100586e0c070141e0161001c180e0283c04193438300a0f0100582007060141e0200b0000e0c3706c1e0601005c180e3283c045d0039b01c050100452007060380a02008a57ee0e0283c0c020c845c18052900802170039e41c050e81804017
  | 7, 1, 3 => 0x6038b00f0300802e0c64014060200801c18ab0d83c0401003a046e050780444007060381e23008b800e0e02824340200801c1c050780444840038301c050780802c77630380a0f0100400eb40483c04010b801c18051a8080217003838e80f010045c007238141e030100400e0c628141e0200801c180e0580802290039b00a0f010042e007
  | 7, 1, 4 => 0x60380acb0100400e0501004521708801c18ca0283c042c00b838280907808020073c8380a3a0100400e001b8146a02008018180e0283c042c0cb8301c050780592007408dc1e02008b800e0e33820040108801c1c050483c0c020cb8381e02008b90800706014a00f0106400e0c0583c04010b801c180e0283c045e00b8480a090780802007
  | 7, 1, 5 => 0x719c12080100400e0c050141e0200801c180e0780802681738301cd10780802007060380ad00100400e0c07014a80200801c1c0f03008022e08b8301c0507804446870606c1e1a0100400e0e0483c100601005c180e0283c04cf00bb383e050780802007071c01e020089000e0e380241e2300801d9a0e0283c0401003b301c050780866017
  | 7, 1, 6 => 0x60380a0f01005b2e0e6c0241e0200801c180e4382004010038301c0507808327c743038120f0300802e0c0d80c100200801c18d72e03c04010038300a02009a052177060380ad60100400e0e23024360f01005c1c0907808022e0038301c050780802d57063500a0f0100400e0e32b4c1e0200801c18a60280c0c0200b8380a1d01005a4007
  | 7, 1, 7 => 0x70146a020084400e0c0701406022e801c18050780802176db8301c0f010b0022e706038ca0f0106400e0e0483c0c02008b9c185007808022e0038301c050c88852007060386c0f0106400e47070141e6200801c18da0283c04010038303e0501004520070601416030100400e050480802290b801c1c05290080211003830280f0400802007
  | 7, 1, 8 => 0x50120f0100400c0c07808322e0b801c181407808022e0038314c0501004260070701412520100400e0c07014100210005c1c0b07808021100383812030400802007038141e030100400e0c0703c04016f001c18dd0280c04010038300a0f0c8882e007060500a0f0088800e0c07008322917001c180e0283c04dc00ba046e051a80802007
  | 7, 1, 9 => 0x60380a0f010a802e3b07014040114801c18e40a03c04010038301c0504008ba00702928a00f0100400e0c090141e0200801c180e0f18c04010038300a0f010042ee37070148c090780832e0c073881e0601005c180e0283c02223e38301c050d00802007063840a0200b8000e0c07170040114801c1c090d83c04190038301c050100452df7
  | 7, 1, 10 => 0x7024160f0100400e3b0283c04010b801c180e07988022e0038388c090782004017061b8360f0106400e0c07014340601005c180501004527c0bb830360f01005cc007060386c0f0088800e79070143a020c801ce0140483c0401003830b80f010042e007238380a0f0300802e0e028246a0200801c180e07808022e3e3831ca050780802007
  | 7, 1, 11 => 0x7024360f0088800e050780802240b801c180f008885c170038301c050780840197061b8361a0100400e0e02808026814845c1c050780802ea003838860507818040170602c1e030100400e0e0283c040174801c181f0f03c0401003ba01c0507808020070701404011489000e0c090141e0601005c180e00888522e0038301c0507b9c02007
  | 7, 1, 12 => 0x670383c0f0100400e0c070141e0200bbdc18057703c04010038301c670401804017070141202009a052e0c07014a46200801c1c050786444110039e41c050e80444007070241e020097c00e0e230241e02008b9c3e050780802110038301c050e80840017070148c090780444e0c070141e0276805c180e0283c04ec00b839d6090400802007
  | 7, 1, 13 => 0x43038120f0106400e0c03814060200801c180e1b0d404010038301c050b00802007071c0120f0300802e0c5301406020c801c18050780802173bb8306e050780858017060140c02008a42ee0e0483c0c0224005c180e0400802f00038381e020c8b8220073c8383a02008b800e0e0483c10020c801c186e0d83c022200383894650780802007
  | 7, 1, 14 => 0x6039f00f0100400e07070141e0601005c180e3c00802f70038380a2107818040177b0380a0f0100400e0c0286004010b801c18f50283c042c00b8301c050780802f47060380a460780832e0e028241e1911001c180e0780840011739b01c02008a45c007798380a0200bc800e1f028241e0200801c1c5c0780802110038300a0f010042ef17
  | 7, 1, 15 => 0x71d00a02008a400e0c09014100200801c180e07808ba2e0038141e02009f02e1173603c04011705c00e0e0483c04017e001c1cb40483c04010038301c052901804017060380a350100400e0e0483df60200801c1c0907808322e0039b01c0507808020077d038120f0100400e0c07078040114801c180e0283c04017cb8301c1b0d00802007
  | 7, 2, 0 => 0x408dc0a02008a400e0c53014060111001ce8050780802170038380a02008a508007060380a350300802e0c2e03c060200801c180e0283c041949b9b01c050781804017063f80a0f0300802e0e049701e0200801c180e0288c02290038301c0b0780802007060380a0f7e80400e0e07804442e08801c181e078080217003838120f0400444007
  | 7, 2, 1 => 0x7014940f0117400e0c074081e0200801c0a0907808027c0bb8301c052303c0222706039d6080100400e0507808021742001c1c150d83c04010038301c0b0781804017062980602008b800e0c070141e0280801c1c05078080300003b341c0f010045c007060141e230085c00e86070241e0111001c180e0780802ff003838120f01004e4007
  | 7, 2, 2 => 0x710c0a0f0106400f07070141e0200801c1c050483c7a0200b8301d060780802007060141e02008f000f05070241e0200801c1c74028600401003830240507808320070701494030100400e0e0483c040182001c180e0283c050300381c1c050180802007060388c0f010045ce0c0701434020c801c1c0907804442e0038380a060100452117
  | 7, 2, 3 => 0x60381e0200a4c5ce0c070141e0200c29c181207820040100390c240507808020070701430020084400e000606c3402008018180e640200401003a980e05018080200736038120f0100400e0c0283c04013405dc1805078080231003838120f0142402007071c08c090780802e0c07014302300801c0a0f03008021708b8301d080780802007
  | 7, 2, 4 => 0x70781e020084400e0c071701e6200801c1c150283c041900391c1c050780444007060380b0e0108002e0c07014040114a55c180e07808030d0038301c0f0100618007060380a021600452e0e028240c02008a5c181f0283c04010038300a500100452007360381e0200c2c00e0c070701e0200801c1c430782004010038301c050780802db7
  | 7, 2, 5 => 0x60380a9b0100452e0c0283c042c0085dc8e0e07808022e0038301d150780802007060380a1a0088800e0e04c501e0200801c0a090781804010bb8301d13078080200706038ce080106400e0e1b8d81e0200801c1c0907c480401003838b9110780802007071d00a0f1180400e0c0702c060200801c180e0280803100038301c0507808030f7
  | 7, 2, 6 => 0x619c24080100400e0e0283c04018c001c18a60580c04010038301c058b80802007070141e230084400e0c070141e0200b8dc1c050486004010038301c1a010045c0070710c0a0f0088800e790f8143a0200801c180501064521700383028050100452007060480a0f0088800e0c07014680601005c181f0283c0c0200b8301c050780803167
  | 7, 2, 7 => 0x383c090780802007060380a0f010ac02e0c07014920601005c180e0280802293e3b5c121b0780802007060381e06010645ce0e2183c040117001c6e0507808031a0038300a0f4e808021770719c86080100400e0c07016320200801c181207808022e0038301c050780802df7
  | 8, 0, 0 => 0x380a0f0100448007000301c0f008885c007660301c050781804018370380a090780802008060380b1f0100452008000300a0f01004f8177060380a0f8f00802008430380a0f0100422008060394e050780802008060380a0f010063a008670301c050780832008060141e028e0042e008060380b1b0780802008060386e050780832008060381e02008a45c008000ec1c050780802007
  | 8, 0, 1 => 0x60381f26010045c008430380a090780802008073900a0f0100422008928301c0507808020083c8380a0f0e80802008060380a0f0149002008060380a0907818040180603a46050780802008060141e020085d2e008910380a0f0100422008060163e0f010042e008070141e02008b822008060380b210780802008060380a0f90008020087a91c1c05078080200807014120f0400802008
  | 8, 0, 2 => 0x60380a0f010064e008060380a730780802008670301c0f010045c008061c00a0f010042e008910380a09078080200807014120f010045c008060386e0f010045c008558380a090780802008060380a0f01005a4008000301c050300802297408386e050780802008073ac0a09078080200806038e0050100452008060386e050780444008060380a0f0300858018062a01c050780802008
  | 8, 0, 3 => 0x5f0301c050780802008063d41c0f010045c008000301c050c00802007798301c050100452008073900a090780802008060380a0f01005e0008060380abb0780802008063d41c05078044400806038f0050780802008060380a0f12808020080635c1c050780832008060380a1b0781804018530380a0f0100422008000300a0f030080217706038ce05078180401806014fc0f010042e008
  | 8, 0, 4 => 0x60380a0f0100654008060380a0f018180401800038e8050780802007408300a0f010042e008064a41c050780802008062d00a0f010042e008062980a0f0180802008070163e0f0100422008060380a500780802008530380a090780802008062bc1c050780802008000301c1e078080200706038e0050c00802008408301c050100452008060380a0f9400802008001b01c0f010045c007
  | 8, 0, 5 => 0x6014c60f010042e00806038e0050788c02008061b81c050781804018060380a0f9681804018060380a0f010642e00806038280507808020080635c1c0f010045c008002046e050780802007071c0e8050780802008063d41c052900802008000380a0f01005080073c8301c050780832008060380a63010045200806038121b07808020080603a58050780802008064ac1c050780802008
  | 8, 0, 6 => 0x430301c050781804018060380a0f980080200806038ce050400802008060380a0f01005ee008000301c050780802687060380a0f0100426008062ac1c0507808020080603a5e050780802008070141e02008465c00806039d6050780802008000380a0f0300802117060380a0f010057a008071c00a0f0100422008060380a0f040180401807014131f0780802008060380a0f0106422008
  | 8, 0, 7 => 0x380a090781804017000300a500780802007910301c050781804018060380a0f03008022e8060380a0f0d008020083c8301c0f010045c008071c00a090780802008060380a0f008882e008060380a090780832008060380a0f0300840018060380a0f9a00802008998301c0507808020083c8301c050780444008060380b320100452008988301c05078080200806039b0050780802008
  | 8, 0, 8 => 0x6038ce0507808320080003028050780802007060380a0f010066e008060380a030400802008060141e020085cfa008060380b360780802008060381e02008b82200806038120f0400802008000301c050106452007408380a0f0100422008060381e02008b82e008060380a0f0088822008000301c050780858017060380a0f0100634008074d40a0907808020080603990050780802008
  | 8, 0, 9 => 0x719c860507808020080603a74050780802008408380a090780802008000301c0507808027c7061c0280507808020080619c24050780802008062981c050781804018060380a090780444008060380a0f0147002008061b81c1b0780802008060381f39010045c00807014c60f0100422008060141f38010042e008060380a1b0780832008060380a0f0e81804018000300a0f010642e007
  | 8, 0, 10 => 0x60380a0f0180832008060380a3a07808020089e8301c050780802008060380a0f0100678008000301c650780802007670386e050780802008060381e02008ba16008064ec1c050780802008000301c050088852007000301c360780802007060141e02008a42e008060380a0b0780802008910380a0f0e8080200806038120f010045c00806038360f040080200806038ce0f0400802008
  | 8, 0, 11 => 0x60380a1d0180802008000301e02008b82e00706038ce0f010045c008061801c050780802008060380a0f0300802938063741c050780802008060380b1f0781804018063d41c5c07808020080635dea050780802008060380a1b0780444008000300a0f008882e00706038ce050780444008060380a0f9f808020089f0301c0507808020080701412630780802008000301c02008a45c007
  | 8, 0, 12 => 0x60380a0f0400832008061b81c050d00802008060380a7e0780802008060386e050100452008065001c050780802008060141e020085d66008000380a460483c04017060380a0f01004be008063841c050100452008060380a0f290080200806014c6500780802008061b81c05078083200800038121b0780802007060380a0f01005cc008060380b26010045200806038360f010045c008
  | 8, 0, 13 => 0x60380a0f0180444008060dc0a0f010042e00800030dc1b0780802007060380a0f1a80802008000380a0f0106422007670301c050100452008001e41c050e80802007060380a0f030089001806038e60f010045c008060380a0f0100682008060380a0f010065c008060380a2d0780802008060141f26010042e0080603a6a05078080200806039c81b0780802008062981c050180802008
  | 8, 0, 14 => 0x61b81c050780444008063d40a0f010042e0087d0301c050780802008070141e02008a422008000301c050780840017a18301c050780802008060381e03010045c008798301c050780802008060380b420780802008063d41c050100452008430301c050780832008408301c360780802008060380a02008a5c0008670300a0f010042e0083c8301c05318080200806038e0050781804018
  | 8, 0, 15 => 0x38120f0400802007060381e08010045c008060380a5c0780802008060380a0f0300866018000380a0f008882200706039c805078083200806038c6650780802008060380a0f0400444008061b81c0f010045c0083c8303e050780802008060380a0f01005f8008060380b4407808020080603968050780802008000380a090780832007060380a0f7d80802008060380a0f010645c008
  | 8, 1, 0 => 0x70141f260100422008062981c0507808320080603824050780802008430301c0f010045c008065141c050780802008000314c05018080200707014120f0100452008430301c050780444008060380b0e07818040180635c1c05010045200806038e0090780802008060380a0f01004e4008060380a0f01004d0298060380a0f0e80832008000381e02008b822007408301c050781804018
  | 8, 1, 1 => 0x73902a050780802008670380a0f010042200800038120f010045c007910301c0f010045c008828301c050780802008060380a0f0100608008060380a0f010068e008000301c052303c04017063281c050781804018000380a090780444007910301c050780444008060380a0f008885c0083cb381c0507808020080603a8c0507808020080635c0a0f010042e008002181c090780802007
  | 8, 1, 2 => 0x70141e020084694008060380a02008a42e008062981c050780444008060381e1d010045c0083a8301c050780802008060380b4907808020083c8301c050100452008000301c0507808029377a8380a0f0100422008060380a0f990080200807014120f9300802008a40301c050780802008060380a0f0e8044400806039c80f010045c008360301c050780802008060380a0f0142402008
  | 8, 1, 3 => 0x7a8380a090780802008000301c050d00802007060380a630180802008060380a0f9c008020080652c1c05078080200806039420507818040180011c1c050780802007062981c0f010045c008060380a02008a422008060380b140780802008060380a6307808ba0083c8300a0f010042e008670380a090780802008060380a0f8900802008060dc0a0f0180802008060380a0f01004fa008
  | 8, 1, 4 => 0x603a3e0f010045c008060380a0f010069800806038e00f04008020085301c1c050780802008060380a090100452008060380b1f0780444008060380a1e07808020086b8380a0f01004220080635c0a1b0780802008000301c0507818041974c0300a0f010042e0080003886050780802007360380a0f010045c0080003024050780802007063d40a0f0180802008060141e020085c22008
  | 8, 1, 5 => 0x300a02008a42e00706038ce05010045200806038e00507804440080753c0a090780802008408301c050780832008061801c0f010045c0086b8380a090780802008000301c6704008020070603a9c050780802008060380a029200452008000382a050780802007060380a0f03008022983c8301c1e078080200806014120f010042e008065341c050780802008060380a630400802008
  | 8, 1, 6 => 0x60380a630780832008063d41c050798802008070141e020085c2200806014360f010042e0080619c0a0f010042e008063841c050780802008000301c0f03008022e700038e0090780802007060380a0f0c00802008062981c0b07808020083c8380a0f010042200806038e00f010045c008060381e02008b8be008060380a0f0100488008060380a0f0100566008060380a1b0100452008
  | 8, 1, 7 => 0x7014120f010042e008001b01c0507808020073c8380a090780802008408301c050780444008060380a0f01005c0008060386e050781804018060380a030100452008000301c052900802007060380a02008a5e4008370ec1c050780802008000380a4a07808020070001c1c05078080200706039c870078080200806038f0050100452008070141e020084508008065401c050780802008
  | 8, 1, 8 => 0x6038c60f010045c008000380a02008a422007061b80a0f010042e008060381e02008b8e4008674881c050780802008a88301c050780802008060380a080100452008060380a0f01004b2008000301c0b0780802007063d41c050781804018061b81c050100452008060383e050780802008060141e03010042e008060380a0f0100694008000301c051a80802007408301c0f010045c008
  | 8, 1, 9 => 0x380a090100452007910301c050100452008061ec1c050780802008060380a02008a45c008430300a0f010042e008060380a02008a5ee008000301c0501004d0297060380a650780802008060380a36078080200807014360f0100422008430301c0501004520080603a9e050780802008000141e020085c220070719c0a0f0100422008060380a638f80802008060141e08010042e008
  | 8, 1, 10 => 0x303e05078080200706014360f018080200807014121b078080200800014120f010042e0070719c0a090780802008910300a0f010042e00806039c8050100452008060141e02008b82e008060380a0f01064520080603aa6050780802008360301c0f010045c0080603aa4050780802008060381e02848045c00807014c64a0780802008408301c051a80802008060380a0f01004f8178
  | 8, 1, 11 => 0x4c0301c0507808020083c8301c050781804018060380a9c0780802008370380a0f0100422008060380a0f0100508008061b80a1b0780802008062981c050100452008060141e1d010042e008000301c0f010645c007aa8301c050780802008063900a0f010042e008060380b540780802008000301c050786444007060380a1d0100452008070141e030100422008060390e050780802008
  | 8, 1, 12 => 0x60380a0f0300802118060380a0f9c80802008060380a0f030080217807014120f0180802008060380a0f0088852008000301c5c0780802007062980a0f010042e008070141e080100422008
  | 9, 0, 0 => 0x62981c050780802008060380a0f0e8080200806039c8050780802008000380a090780802007910301c050780802008060380a0f010045c008430301c050780802008000380a0f0100422007060380a0f0400802008061b81c050780802008060380a0f0180802008060380a1b0780802008000300a0f010042e00706038ce050780802008000301c050100452007060380a090780802008
  | 9, 0, 1 => 0x60380a0f010042e0083c8301c0507808020080635c1c050780802008063d41c050780802008670301c050780802008060386e050780802008060380a0f9300802008000301c0f010045c007000301c050780444007060380a0f0100452008000301c050780832007060380a630780802008408301c050780802008000301c05078180401706038e0050780802008060380b1f0780802008
  | 9, 0, 2 => 0x60380a0f0100422008
  | 10, 0, 0 => 0x301c050780802007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffaf2000400ffffd71280080fffffffffffff5ebe6dedfff7ffa8ff23fa1fe0f967fa3ff83f0fa8fa22000400f967d21280080af2a0415f5288afc5003f4f2005cdcd9facb9775cbe6dc9fdf7fc5757fce5ef7fc79abff837dfffffffffffffff0200002402000
  | 0, 1 => 0xaf2f2f15f5f9cafc7973f4f3ccfffa843fff288fffd403fffe0055a0dd2a5407c56a06d00b703cffffffe000400ffffffd280080fa8fa23fa1f80f967d23ff83c0ffaa8435f5288ffe5403fcf200fa8ff22000400f967fa1280080aa0f2215a1f80a947923f483c0
  | 0, 2 => 0x57bc000d770002bfc0001ffaf2f2f15f5f9cafc7973f4f3ccfedffbe000400fdffffd280080fffa843fff288fffd403fffe0050d5fbea0ad77503affc0b0dffffaa843ff5288ffe5403fff2000000001fffbff0000002d7ff7ffa8ff2205e41ff967fa1287c8f
  | 0, 3 => 0xfffa8435f5288fffd403fcf200fa8ff235a1f80f967fa3fc83c0af2f2f0000400afc7971200080fa8fa23fa1680f967d23ff8280fa8a803fa1280f965403ff8200af2f2615f5f88afc7923f4f3c03a8a8031a108038654007c8200af2f2f15f5f9cafc7973f4f3cc
  | 0, 4 => 0xaf2f2f15f5f9cafc7973f4f3ccffafaf2000400ffe7d71280080af2f2f10c1d14afc7971b4d3cc05700ddfffbff069805ed7ff7f5cdcd9facb9775cbe6dc9fdf7fa323260534688a341923602080ffffffe000400ffffffd280080af2f2f15f5f9c0e86052d4f34c
  | 0, 5 => 0x5705dc05e07f06982dc007c3f05700dc05e01f069805c007c0ffffeddffffbffffff6dfffff7ffffa843fff2885ebc402dffe00fffffffffffff5ebe6dedfff7fffafff3ff5ffc5ea66d2dff37c50d0d0ea0a063503868c0b0c33af2f2f0a0a463afc7971230cb3
  | 0, 6 => 0xfffa842000000fffd401280000fa8ff23fa1680f967fa3ff8280af2f2f15f5688afc7973f4f280af2f2f15f5f9cafc7973f4f3ccffffffe0004005ebe6dc080000fffa843fff288fb6540368200000057bca0ad770002bfc030dffaa5f22d5abf83a95f92ff48fc3
  | 0, 7 => 0xc5757fce5ef7fc79abff837dffef7f7fdffffffefdfbfff7ffffaf2f2f15f5f9cab4792360208000557bc00ad77001abfc000dfffffff62000400fffffa1280080fffffffacbd77ffffffdbfdfffaf2f2615f5688afc7923f4f28050d0d0ea0a063503868c0b0c33
  | 0, 8 => 0xffffffe000400ffffffd280080ffffffffffffffb67fa3682080fffa843fff288fffd403fffe0005757fc05ed7f069abfc007dffffafff2000400ffe7ff1280080fa8fa235a1f80f967d23fc83c0af2a54d5f52ebafc528ff4f233fffa842000977fffd40128017f
  | 0, 9 => 0xaf2f2f15f5f9cafc7973f4f3cc00057bc000d770002bfc0001ff50d0d0ea0a977503868c0b0d7f50d0d9ea0a07750386dc0b0c3ffffa843fff288fffd403fffe00ffffffe000400ffffffd280080af2f2f15f5f9cafc7973f4f3ccfa8ff23fa1fe05826682df8370
  | 0, 10 => 0xfa8a89ffa1297f96545fff820f50d5ab2a0ad14503ad700b0dccffffa62000400ffffd21280080af2f2f15f5f9cafc7973f4f3cc057576005ed68069aba0007df0af2f2f15f5f9cafc7973f4f3ccfffa843fff288fb65403ffa200fffa843fff288fffd403fffe00
  | 0, 11 => 0x57004005e0080698000007c00fffffff5f5f9c5ebe6dedcf34cc5757fce5ef7fc79abff837dfffa8ff23fa1fe0f967fa3ff83f0000050dfffbff000028ed7ff7faf2f2f15f5f9cab47923f4a3c055f0ddea5e07f56b86dc0b7c3ffa8ff23fa1fe0f967fa3ff83f0
  | 0, 12 => 0xffafff3ff5ffcffe7ff3fff3fcfffffffffffff523affe4b2dfffa8ff23fa1fe0f967fa3ff83f0ffffffe05441cffffffd28708cffffffffffffffffffffffffff5cdcd9facb9775cbe6dc9fdf7ffadff2e000400f97ffad280080fffa8dffff29ffffd45ffffe0f
  | 0, 13 => 0xaf2f2f15f5f9cafc7973f4f3ccfffff63ffffe8fffffa3fffff00000001febbf70000002d7df7fffffffe05e41fffffffd287c8ffffffffffffff52384024b2c00ffffffe014408ffffffd282080af2f2f15f5f88afc7973f4f3c0fffffffffffff523868e4b2c33
  | 0, 14 => 0xaf2f2f15f5f9c02029724021ccfa8ff2ffa1fe3f967fafff83f3fffffff5f5688ffffffffcf280ffffffe000400ffffffd280080af7f2fd5fff9fafdf97ff4ffcf05200d005401c068005000700cfffffffffffff020000240217fffffffffffffffffffffffffff
  | 0, 15 => 0xaf2f2f15f5f9cafc7973f4f3ccaf2f7fd5f5fffafc7bfff4f3ff00052b0000d1400029700001ccfffffffffffff0202bfe4021ffffffaf35f5f9cffffd73fcf3ccfffa843fff288fffd403fffe00fffffff5f5f9cffffffffcf3ccfadff2ffabfe3f97ffafff8ff3
  | 1, 0 => 0xffaff63ff5fe8ffe7fa3fff3f0ffffffffa1fe0fffffffff83f0af2f2f15f5f9cafc7973f4f3cc0000001fa1be00000002d7837005700dc05e97f069805c007d7ffa8ff23fa1fe0f967fa3ff83f0ffffffffff688ffffffffffe800000001fffbff0000002d7ff7f
  | 1, 1 => 0x50d0d0ea0a000503868c0b0c0005700d005e01c0698050007c0cfa8ff23fa1fe0f967fa3ff83f0fa8ffbe000400f967ffd280080ffffffffffffffffffffffffff00057bc000d770002bfc0001ffffffffffff6885ebe6dedffe000000000000000049805c97df7f
  | 1, 2 => 0x57bc0004000002bfc000080fffa843ff5288fffd403fff200fffffffffffff52206824b203000057bc000d770002bfc0001ff0000000000000a141921200080fffa843fff2ebfffd403fffe3305700dca5e07f069805c037c3ffa8ff23fa1ff7f967fa3ff83ff
  | 1, 3 => 0xa141921200080fa8ff23fa1f80f967fa3ff83c0fffffffffffff5ebeffedffffffa8ed03fa1be0f967683ff8370fffffffffffff5ebe6dedfff7ffffffffffffff021800e402c03ffffffffffffffb67fa3ffa3f0ffffffe000d77ffffffd2801ff
  | 1, 4 => 0xffffffffffffffffffffffffffffffaf3ffff9cffffd73ffffccfffa843fff288fffd403fffe0005700dc05e01f069805c007c0ffffa843fff288fffd403fffe00fa8ff23fa1fe0f967fa3ff83f0fffffffffffffffffffffffffffffa843fff288fffd403fffe00
  | 1, 5 => 0xffffa63ffff88ffffd23ffffc0fffa843fff288fffd403fffe00fffa843fff288fffd403fffe0000057bc000d770002bfc0001fffffff63fff688fffffa3fffe8050d0d0ea0a063503868c0b0c33ffffffe00a403ffffffd280c83ffffffffffffffffffffffffff
  | 1, 6 => 0x1ff5bfc0000002d7f37cffffffe000400ffffffd280080fa8ff23fa1fe0f967fa3ff83f0fa8ffbffa1ff7f967fffff83ff0005720000d600002ba00001f050d0d0ea0a063503868c0b0c33af2f2f15f5f9cafc7973f4f3ccffffffe000400ffffffd280080
  | 1, 7 => 0xfffffffffffff523868e482000ffffffffa1680fffffffff8280000050c000063000028c00003300057bc000d77a143bfd2001ffef7f7fdffffffefdfbfff7ffff50d0d02a0a06050386800b0c3005700dc05e01f069805c007c0faf2a0415f52880e84002d4f200
  | 1, 8 => 0xfffffffffffff020005e40200fffffffe000417ffffffd28008ffffa843fff288fffd403fffe00fa8ff23fa1fe0f967fa3ff83f0fffffffffffff1220402482000a323260534688a34192360208000057b0000d740002bf00001fc00057bc000d140002bfc0001cc
  | 1, 9 => 0xffffaf3ffff9c5ebe452dfff4cfffffffacbd77ffffffdbfdfffffffffe05e408ffffffd287c80ffffffffffffffffffffffffffaf2f2fd5f5f9fafc797ff4f3cffffffffffffffffff6dfffff7fa323260534688a341923602080ffafaf3ff5f9cffe7d73fff3cc
  | 1, 10 => 0xfffeddffffbffffff6dfffff7faf2f2f15f5fffafc7973f4f3ff0000000000000a141001200000fffa843fff288fffd403fffe00fa8ff22000400f967fa12800800000000a0a0630000000030c33fa8ff23fa1fe0f967fa3ff83f0af2f2f15f5f9cafc7973f4f3cc
  | 1, 11 => 0xfffa843fff28852384024b2c0005700dc05401c069805c00700cffffaf3fff688ffffd73fffe80ef7f7fdffffff4e9e2ded7ff7ffffffffffffff02029724021ccfffa843fff288fffd403fffe00fffffffffffff0200002432c33fffa843fa1280fffd403ff8200
  | 1, 12 => 0x5cdcd9facb9775cbe6dc9fdf7f000009c000017000005c00000ffffa84ffff28bfffd40ffffe03fedffbffebff7fdfffffffdffffffffffffffff0202ba24021f0fa8ff23fa1fe0f967fa3ff83f0fffad4ffff2ebfffd68ffffe3350d0802a0a00050384000b0c00
  | 1, 13 => 0xfffffffffffff0200002402000fffa843fff288fffd403fffe00fffff63ffffe85ebe682dfff70fffffffffffff5ebe6dedfff7fffafff35f5f9cffe7ff3fcf3cc0000001fffbe80000002d7ff700000001fffbff0000002d7ff7fffffffe000400ffffffd280080
  | 1, 14 => 0x5080d02a0006050206800b0030ffffffe000463ffffffd2800b3fffffffffffffffffffffffffffffffffffffff020028e402033ffffffea0a463ffffffd2b0cb350d0d0e000000503868c080000fffffffffffff0202bfe402080005000c00a003001800c000c03
  | 1, 15 => 0x5700dc05e008069805c007c00fffa843fff288fffd403fffe005cdcd9facb9775cbe6dc9fdf7f00000000000000000000000000aa0a0015a1280a945003f48200fffffffffffffffffffffffffffffffffffffff0200002402000fa8ff23fa1fe0f967fa3ff83f0
  | 2, 0 => 0xffffffe000400ffffffd280080fa8ff235a1680f967fa3fc8280fffffff5a1f80ffffffffc83c0000000005e01f0000000007c0fc5757fce5ef7fc79abff837dfffa8ff23fa1fe0f967fa3ff83f03a8a8031a108038654007c82000000001fffbff0000002d7ff7f
  | 2, 1 => 0xfffffffffffff0200922402080ffffffffffffffffffffffffff05700dc05e01f069805c007c0f05700dc05e01f069805c007c0f05700dc000000069805c000000fffffffffffff0200002402000c5757fce5ef7fc79abff837dfffa8ff23fa1fe0f967fa3ff83f0
  | 2, 2 => 0xaf2f2f15f5f9cafc7973f4f3cc50d0d0ea0a063f179fad2b0cb3fa8ff23fabfe3f967fa3ff8ff3ea0f721fa1fe0e947ba3f783f0fa8ff23fa1fe0f967fa3ff83f0af2f2f15a1f80afc7973f483c0fa8ff22000400f967fa128008050d0d0ea0a063503868c0b0c33
  | 2, 3 => 0xef7f7fdffffffefdfbfff7ffffaf2f2f0454f1cafc7973a071cc00012200004000000920000080c5757fce5ef7fc79abff837dffef7f7fce5ef7fefdfbffa37dff0000000000977000000000017faf2f2f15f5f9cafc7973f4f3cc0000001fffb9c0000002d7ff4c
  | 2, 4 => 0x11a10800000000548200ddfdfffedff7fdfbefff9ffffffffffffedff7ffffffffbfffffd5f5ffee5ef7fd7bafff8b7dffffffffffffffffffffffffffffffffffee5ef7ffffffffab7dfffedffbffebff7fdfffffffdfff8d2d2f14d5f1c8f8697394f3cc
  | 2, 5 => 0xffffffffffffffffffffffffff0000001fff2880000002d7fe00fffffffffffffdfbefffdffffffeded9ffebbf7fdff6dfffdf7fffffffffffffffffffffffffff00000005342880000002402000fffeddfacb977ffff6ddbfdf7faf2e0d15f5b9cafc7053f4f34c
  | 2, 6 => 0x10808020000001020400080000ffffffffffffffffffffffffffffffffee5ef7ffffffffab7dffddf8843edf208dfbc4039ffe00ffffffffebff7fffffffffdfff5cdcd9facb9775cbe6dc9fdf7ffffffffff5ffcffffffffff3fcae0f2b15e1f94adc7973f4d3cc
  | 2, 7 => 0xd88df23e81f60d926fa39f83f0ffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000ffffffee5ef7ffffffffab7dfffffa843acb000fffd401bfde005dfcddfadf97f5ebe6dc9fff7f5cddfbfacbd775cbeffc9fdfff
  | 2, 8 => 0xfffa842e5e208fffd403ab7c00ffffffffffffffffffffffffffef7a041fff288efdd003f7fe00fffffffffffffffffffffffffffa8ff22e00f60f967fa3ab01f001200400140080200000002000ffffffffffffffffffffffffff
  | 2, 9 => 0xfedffbfacbd77fdffffdbfdfffffafff3fa1fe0ffe7ff3ff83f0fffff63fa1fe0fffffa3ff83f022020001200802041000600000ffffff3fffffcffffff3fffffc00000015f5b9c0000002d4f34cfa8ff23a81d60f967fa1bf83f0fffffffffffe8ffffffffffff0
  | 2, 10 => 0xfffffffffff9cfffffffffffccef7f7fdffffffefdfbfff7fffffeda803feb280fdfd403ffde00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffff0f0000000ffff870000000fffffffffffff0c366480ecb2af00ff03f01fe0f007f83ff03f0f00f000000000f0078000000000f000000f00000fc0003f0f0000cccc8b8c98520c366480ecb2ac03037460672dc3881b78134d5fffffffffffff0000000000000
  | 0, 1 => 0xf0f0f00f1f9c0fc7873f0f3ccfff0003ffe000fff8003fffc00ff00ff3ff007cffc07f00ff03cffffffc000000ffffffc000000f00f003f01f80f007803ff03c0ff000000f0000ffc0003f0f000f00ff00000000f007f80000000000f000001f800007803f003c0
  | 0, 2 => 0xfffc001fff0007ffc0003ff000007000070c0380033f030c4fccff88000000fc37fc8000000f030003f06000f388003ff3400f0ffffff0fffff03fffc0f0fffff00003ff0000ffc0003fff0000000003ffffff0000003fffffff00ff000fe01ff007f8000fc0f
  | 0, 3 => 0xfff00000f0000fff8003f0f000f00ff00001f80f007f83f003c00f0f0f00000000fc7870000000f00f003f00000f007803ff0000f000003f00000f000003ff00000f0f0000f1f800fc7803f0f3c03fcfc8b9f98d23c77e487ecb2a000f070001f8c0387833f033c4
  | 0, 4 => 0xf0f0f00f1f9c0c0784000c308ff0f0f0000000ffc78700000000f0f0f00c18100fc787000c3080ff00ffffffff0ff807fffffff000cc0380184000066000e0320f3333747367adf3c99b7f134d5ffffffc0000000ff7e780000000f0f0f00f1f9c0c0604000c308
  | 0, 5 => 0xff0ffc0fe07f0ff87fc00fc3f0ff00fc0fe01f0ff807c00fc0f0fccc8b8f98520ff664bfefb2afff0003ffe0000c300000ec800f03ff77f07fed00066000e0320ff0fff3ff1ffc0c066400ec328f0f0f0ff0e063f03878c0f0c330f0f0f3f0e0630fc78700f0c33
  | 0, 6 => 0xfff0000000000fff8000000000f00ff03f00000f007f83ff00000f0f0f00f00000fc7873f0f0000f0f0f00f1f9c0fc787000c308ffffffc0000000c36648000000fff0003ffe000f000000000000000fffff0ffff0007ffc0f0fff00ff00c00ff83003f80ff00fc3
  | 0, 7 => 0xc030300606720c3881838134d0c03037460672dc3881b7f134d50f0f0f00f1f9c000780000000000ffffc00ffff003fffc000ffffffff00000000fffff800000000fcfcfb8c98520ff7e780ecb2a0f0f0000f00000fc7803f0f000fff0f8fffe073fc787cc0fcc3b
  | 0, 8 => 0xfff0374000000fff81b4000000ffffffffffffff007f80000000fff0003f06000fff8003ff34000fffffc0fffff0fffffc00ffffff0fff0000000ffc7ff0000000f00f000001f80f007803f003c00f00f0c0f00630fc078ff0f033fff0000001ffffff80000003ff
  | 0, 9 => 0xf0f0f0001f8c0fc7873f033c40fcfffc0f9fff0c77ffc00cbfff0f0f0ff0fffff03878c0f0ffff0f0ffff0e07ff0387fc0f0c3ffff0003ffe000fc300000ec8000fcfcf80000000ff7e780000000f0f0f00f1f9c0c07843f0c3c8f00ff03f01fe000066000e0320
  | 0, 10 => 0xf0000fff0001ff00007fff000ff0ff0f3f0ff9cf03f8700f0fccffff000000000ffff8000000000f0f0800f1f900fc7843f0f3c80ffff000fffe00ffff8000fff00f000700f070c0fc0033f0f0c4fff0003ffe000f0000000e00000fc00038f80000ff0003fef800
  | 0, 11 => 0xff00000fe0000ff800000fc00ffffffc0f1f9c0c3664800c308000007000070c03800338030c4f000303f00720f000183ff00d00000f0fffffff000078fffffff0f0f0f00f1f9c0007800000300fff0fffffe07ffff87fc0ffc3ff00ff03f01fe00007e03fe03e0
  | 0, 12 => 0xff0fff3ff1ffcffc7ff3fff3fcffffffffffffff03fffc0f0fff000fc03801fc00007e03fe03e0ffffffc0f001cffffffc00f00c0fcfcfb8f9fde0ff7e7bfefbee0cc00038c80000c300000ec800f0fff0c000000f03ff8c000000fff00ffffe01ffff807ffffc0f
  | 0, 13 => 0xf0fcf80f1fde0fc7e7bf0f3eefffff03ffffe0fffff83fffff00000003fc9ff20000003ffcbfaffffffc0fe01fffffffc00fc0fffffffffffffff0380000f0c00ffffffc03600dffffffc0034050f0f0f00f1f800fc7873f0f3c0ffffffffffffff03878c0f0c33
  | 0, 14 => 0xf0f0f00f1f9c00078700003ccf00ff0ff01fe3f007f8fff03f3ffffffc0f0000ffffffff0f000f03ff74000000f38ffb40000000fff0fc0fff9f0fff87ff0ffcf0f000f00f001c0fc007000f00cfffffffffffff00000000003fff03ff77f07fedf38ffb7ff37f5
  | 0, 15 => 0xf0f0f00f18100fc7873f0f3080f0fffc0f1fff0fc7ffff0f3ff000f0f0001f9c00078700003ccfffffffffffff0007ffc0003ffffff0f00f1f9cffff873f0f3ccfff00006f6000fff8003f1f400ffffffc0f1f9cffffffff0f3ccf0fff0ff0ffe3f03ff8fff0ff3
  | 1, 0 => 0xff0ff03ff1fe0ffc7f83fff3f0ffffffff01fe0fffffffff03f00f0f0700f1f8c0fc7833f0f3c40000003f01fe00000003ff03f00ff00fc0fffff0ff807c00ffffc00ff03e01fe0c007f83ff03f0fffffffffe000ffffffffffc0000000038f9fde0000003fefbee
  | 1, 1 => 0xf0f0f0ff0e000f03878c0f0c000ff00f00fe01c0ff807000fc0cf00f303f01fa0f007983ff03d0f00fffc000000f007ffc000000ffffffffffffffc37fc80ecb2a000ff74001fed0007fb40003f5fffffffffe0000c366480ec80000000000000000ff807fffffff
  | 1, 2 => 0xfffc0000000007ffc000000fff0003ff0000fff8003fff000ffffffffffffff0007800f0030000fcf8001fde0007e780003ee0000000000000f3c99b7f134d5fff0003ffe063fff8003fffc330ff00ffffe07f0ff807c0ffc3ff00ff03f01ffff007f83ff03ff
  | 1, 3 => 0x3c1833f030c4f00ff03f01f80f007f83ff03c0fffffffffffff0c37ffc0ecbfff00cc03f01840f006603ff0320ffffffffffffffc3e7cc0fcf3bfffffffffffff003800c000c03ffffffffffffff007f800e0320ffffffc001fffffffffc0003ff
  | 1, 4 => 0xf030377f0672df3881b7ff34d5ffff0f3ffff9cffff873ffffccffc0003ff8000fff0003fff8000fc00f80f801e0ff007800f80efff0003ffe0000ff0003fef800f00ff03801fc0f007f83fe03e0ffffffffffffffc37fcbffcbfafcf0003fce000ffb8003fffc00
  | 1, 5 => 0xffff003ffff80ffff803ffffc0fff0003ffe000fff80000ec800fff008bffe012fff804bfffc0af03fffc707ffff00fffc0107fffffff03ffe000fffff83fffc00f0fff8ff0f8f3f03ffcc0f0f3bffffffc00e003ffffffc000c03fffff8bfffff2fffffcbfffffa
  | 1, 6 => 0x3ff1ffc0000003fff3fcffffffc000000fc37fc8000000f00ff8bf01ff2f007fcbff03faf00fffff01ffff007fffff03ff000ff00001fe00007f800003f0f030f07f06061f0087840f04310c0f0f00c1f9c0f87873f0f3ccffffffc706021ffffffc010411
  | 1, 7 => 0xffffffffffffff03878c000000ffffffff00000fffffffff00000000f0c000063000078c000033000fffc001ffff3cfffff137ffc03f374607fadc38f9b7f137d5f0f0f03f0e060f0387800f0c300ff00740fe00d0ff803400fc050f000000f00000c0000000c000
  | 1, 8 => 0xfffffffffffff000007c00000fffffffc00001fffffffc00000ffff0307ffe021fff8187fffc11f00cf03f01f60f006783ff03f0fffffffffffff30306080e0822f33037473672df3c81b7f134d5000fff0001ffc0007ff00003fc000fffc001f9c0007ffc0003cc
  | 1, 9 => 0xffff0f3ffff9c0c360400ecb08fffffff8c9852ffffffc0ecb2affffffc0fe000ffffffc00fc00fffffffffffffffffffc0ecb2a0f0f0fc0f1f9f0fc787ff0f3cfffffffffffffffffe64bffff2af0333747067adf3899b7f134d5ff0f0f3ff1f9cffc7873fff3cc
  | 1, 10 => 0xfffcc8bfff852fffe64bffff2a0f0f0f00f1fff0fc7873f0f3ff0000000000000f3c8003f13400fff00038f8000fff8003fef800000fc000000000007e000000000000003f0e06300000000f0c33f00fc03f01fc0f007e03ff03e00f0c0f00f1f1c0fc6073f0f3cc
  | 1, 11 => 0xfff0003ffe000f0380000f0c000ff00fc0f001c0ff807c00f00cffff0f3ffe000ffff873fffc00cf3f3f46f7fbd0c0604000c308fffffffffffff00078700003ccff30003ff6000ffc8003fff400fffffffffffff00000000f0c33fff0003f00000fff8003ff0000
  | 1, 12 => 0xccfc8b8c98d20c37e480ecb2a00000fc00001f000007c00000ffff000fffe003fff800ffffc03fccff8bfc9ff2fc37fcbffcbfafffffffffffff0007f800003f0f00ff03f01fe0f007f800e0320fff0f0fffe063fff878ffffc33f0f0003f0e000f0380000f0c00
  | 1, 13 => 0xfffffffffffff0c7004800c80acff0003efe000cff8003fffc00fffff03ffffe00c366000ecb20fff0377ffe72d0c300000ec800ff0fff00f1f9cffc7ff3f0f3cc0000003ffffe00000003fffff00000003f07fed0000003ff37f5ffffffc0018d2ffffffc00032a
  | 1, 14 => 0xf000f03f00060f0007800f0030ffffffc000063ffffffc000033fff0377ffe72dfff81b7fffcd5fffffffffffff000078c000033ffffffff0e063ffffffc0f0c33f0f0f0c000000f03878c000000fffffffffffff0007ffc00000000f000c00e003003800c000c03
  | 1, 15 => 0xff00fc0fe0000ff807c00fc00fff0003ffe000fc30003ffc8000fccc8b8f98520c766480ecb2a0fc00880f80120c7004800c80a00000000000000000003f00000ffffffff07fedfffffffff37f5fffffffffffff0007e4800032af00ff03f00720f007f83ff00d0
  | 2, 0 => 0xffffffc0f8012ffffffc00c80af00ff00000000f007f83f00000ffffffc001f80ffffffff003c000000000fe01f000000000fc0ff03037470672df3881b78134d5f00ff03f01840f007f83ff03200fcfc8b8f98d20c77e487ecb2a0000003ffe72d0000003fffcd5
  | 2, 1 => 0xfffffffffffff00019b40000d5fffffffffffff0ff7e7bfefbeefff03fc7fe03ffff81fc01fc1f0fffcfc0ff8df0fffe7c00ff2f0ff00fc0000000ff807c000000ffffffffffffff008184010411cff03fc6fe73fcff81ff81fcdff00ff00601fa0f007f83f103d0
  | 2, 2 => 0xf0f0f00f070c0fc7873f0f0c4f0f0f0ff0e063f3f9fbfff3cf7f00ff03f0ffe3f007f83ff0ff3c00f300601fa0c007983f103d0f03ff07f07fe1f00ff87ff07f10f0f0f0001f800fc7873f003c0f000300000000f000180000000f0f0307f0e021f0381840f0c11
  | 2, 3 => 0xcf3f3f46f7fbdcfcf9f7f1f7dd0f0f0f000070c0fc78738030c400033740007ad00019b40000d5c03fffc607fffc38ffff8137ffcf3f3f460672dcfcf9f78134d50000000001fff00000000003ff0fcf0f80f9f9e0ff787bf0fbce0000003ffff9c0000003ffffcc
  | 2, 4 => 0x39f98d200000007ecb2accfcfffecff7fcfbe7ff8ffffffffffffecff7ffffffff8ffffff0f0f7ff0e76ff3b87bf8f3cf7ffcfffbff9ffefff7ffbfffbfeffffffc60672dfffffff8134d50ccfc8b8c9fd20c37e4bfecbea0c0c0f00c1f1c0f8607380f3cc
  | 2, 5 => 0xfcffffffcffffffbffffffffff0000003ffe0000000003fffc00fffffffffffffcfbe7ff8ffffffcccc8bfc9852fc3664bffcb2afffff77ffffedfffffb7fffff500000007367ad0000003f134d5fffcc8b8c9852fffe6480ecb2a0f0c0800f18100fc6043f0f308
  | 2, 6 => 0x30c0c0b90804230306080e0822cffffffefffffcfffffffffffff03ff7460672df38ffb78134d5ccf0003ece000cfb80038ffc00ffffffffc9ff2fffffffffcbfafcfcf8ffcf873fc3e7cc0fcf3bfffffffff1ffcffffffffff3fc0c0f0800c1f900c07843f0c3c8
  | 2, 7 => 0xc00cf03e01f60c0067838f03f0ffffffffff852fffffffffff2afffffffffe72dffffffffffcd5f030304706021f008184010411fff037460672dfff81b78134d5fff00038c8000fff80000ec8000ffccff8ff85f0ffe67c0eff2f0ccffff8c9fff0c37ffc0ecbff
  | 2, 8 => 0xfc880018d20007e4800032afff0000606000fff8003813400ffff3f7ffffbdffff9f7ffffddcf300006f6000cfc8003f1f400ffffffc6f7fbdffffffff1f7ddf00ff00600720f007f838100d0033007403600d03c8034003405ffffcfbffffdeffffe7bffffee
  | 2, 9 => 0xfccff8b8c9852fc37fc80ecb2aff0fff3f01fe0ffc7ff3ff03f0fffff03f01fe0fffff83ff03f033030001300803041800700000ffffff3fffffcffffff3fffffc00000000f1f9c0000003f0f3ccf00ff03801840f007f800e0320fffffffffffe0ffffffffffff0
  | 2, 10 => 0xfffffffffff9cfffffffffffcccf303746f672dcfc81b7f1f4d5fcc0003fc8000fc30003ffc800ff3fff7ff7ffdffcfff7fff7fdfffffff8f9fdeffffffffefbeefffcfffffff7ffffe7ffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 104 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 104 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 342 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 342 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 342 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 342 then wireAt i else 0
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
  | 6 => 113
  | 7 => 636
  | 8 => 526
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0x95932e609368a6e1908cd9ed9042e2738f1376b28cf6f2258bb0f6058a1c07df8682abc184b65c877a02779079c0850c7954a3517929f28b756cf26375423f537512d0fe7334eee96d86d5bf6aa947506a51646868b0048266d77990636591d662bb3bd95cb52d155b585e385a77ac14562cf13a55f1f0d7546cde84530eba464dfad5ce47cd9aac45b13fbd441ee503439f99a23e0c10933c9806c63a7f17023a2678403677c24134c1e0a9327e79592dbb13be2cd2e9d82c7f3b782b169928228af18f209b47d617760bd016138286156c22da1471549f119ff85f0ee00f870cff19540cf95e9b0cd3393f0597ece8053ef6a6044a667101b1e65200f4df22
  | 6, 1 => 0xfe061adbfc7c266deed03ff4ee12e1cde6216e79e55fcc0fe4cf20eee4798838e46a5180e2e5279fe0a76b4adc91742fdbbf686bdac02bf3da474499d89f2879d405cc96d3b6b923d3864ebfcec49cddcc53c9a1cad823f5c8dcfab5c8cad4e5c845aa05c7888a75c7611707c59c7d6ac53009ffc4009e3ebf557c39b8d68961b5dfa969b5c54178b2abf7deb065a63aad5401d0acc30edbab1d0794a376b3f9a2f2037da0809eca9e5129969dc1159d9a469b9d97e898079785756a97193ea09641cfab
  | 7, 0 => 0x15ff762c15b396c4146f22371451c2091440e36e13eb55f313cb698b12a986431268587c124f85dd12373fbc122f385d120d0f3e11783cc31121d6d510ffcc9c1019c3b40f4e2c5a0f41c54a0ea3b62d0e6fa2b50e4c1ac50d3120af0cff68d80c51f0e90b7efc6a0b39e2650b1c73410a69e8c109d1cbb009a77f1709380fd408f275e108c240fe0822b4a30821f78a07fd99ff07986884076010980754c317071f70ce071d588d06e93d2406e6829306088b0005af99e505adbcb60587632c05521b8605016f4504efe59204a572750484cc9b0442b31803bff9d40321cff90307533202dd727602c3a51a01f097fd01bff0f50164527900ddacaa002734cd
  | 7, 1 => 0x2b8c9e672b30777a2a9d14172a96d1ad2a2fc90329cea10f293625f228b415a328a985ec2871bbbb2871b1f22866c5e2275e829b26bde4b625de164a25d0c4c525ab56a82593567c258a8488254d36b024bad17724b24da02460eddc23daaaca238d974f233efb5323283cb822ee679722b6e41b2277646122646c6f21af3d4421955250219441182174f91120d31e3f20a3afea206a95232022f7f52014f6c61f3b29621ed7b4ba1ed66a431ec5cdd51e2997161dd253aa1d85a3a91cbc460c1bda33fb1bc284e21ac9611a1a8af6b419a6744819a37236199cc2f1195bc1fb1935201218a9740017e67a6017ca85541791d5471720c066169401cb165ad6cc
  | 7, 2 => 0x4312e97642d1ef4d42aa1d8c428bfec141d2ae974128b8584107d10f40f555e240ea1b1a40856ff2405479233f2839c23e89cc553e4485aa3e43a00d3e1a552c3e02b9c43dab0aa53da1925e3c36f7a03c1db8d93c1464d73c0edef13bf93b3a3b2104523b09ebd63b0067963affdd933a82b7e73a6c9e3a390fc926390150a338c556093857c83f382a0789375336a03741d4f1364414c635136af3347febe2342ef2dd3374073f332cb6bc33215d39322ea7cc31d1dc0f31bcdfd3313e1e96311bb38730e893b330be6335305d900f2fa440a72f89bf642f2ce4cc2f0fa6db2ef144472ed47f692ed0eb082e50538c2df7d7e62dd621082c8df84e2bcf2e98
  | 7, 3 => 0x613ae8b160b45d565f84f1955f722f0b5e0501665dfc1d035dd1ec855d9fa2535cf4c7ae5bf685265bc8227d5bc0aead5b9705525b8cfa695acaf7bb5a25d20559ff99ab59c7dc1a59bf075e59927b0c5853edc7583bc26957efe95c56ade68056167e7d55e8acb955a30f0d558e6c9d5476faa352ebb5ae521644bd51eb5c385138b7164fe7f0b84f95f2914f0792e54efcab694ebea1d94e84aa4f4e3b135b4e2db7b74e1cfbd54dfe51f14cafc42b4ca055284c30b8a94bdef1464b2966cb4afd84554a0acb1849da3a1a4992e9974938351d48a6f85548471d1647690df246163cbf45ec0c4145b3ba3645553f88449cab7f448f6a41437976f34361a93f
  | 7, 4 => 0x7f47980f7f172dab7e2965a07e09bf007d7bda417d59a4627d4c2e8a7cfd474b7c0430ef7b72c8097b4e07a07b31f1ee7b0099607ae2b74178d64f7c7802883377e4a88d77dab3ce7791103576f6e0b476c3870175d861e673f4cb4673a361e8725fcfc3723c6b7871f9328570bc95de708c04e06e9a1bbf6e1219f96da4a7696cda83836caebc0f6cab3c426bf320536af4d6c769d70fb96983ba1369374aad68e8ec606863a4fe677801c76769073667608054664bf56965e4323565e238a965cc1b06653b971b65397e876524d4b4650f26ef64e7d4c5648300ed641bf16463e0daa36333ab2062cc022362981dbd621c3cdc61c56d4a617bcd0261708855
  | 7, 5 => 0x9bfd82819a5a1d339a552cae99a96ef699563fa098ee363e988b170a9805368397acbdb1976c1c419734bba0972cc10596cc420f9695d39b95e455a795a3c70c943f0d8693eaaedf938c4e499347b7de91e8810f91c827d091b24d65911123ba90f0aafb90e37b61907867848ffb306c8ff1716e8f156fc48e19a2138da15e9c8d8912f08cef61e18cc8c5068c384a368c2d62ba8bc0f1b589a4f14a8896c6c1888863b08822531b87e6404787d8f01a8786759c86af2c82868e9052867edc2c85ad787d85325e86846045eb840328a083e9d2f583d8973a83d55b4e83b5fb2483b3d10982af60f1815b09a2805cd3f8802d20f97ff077797fa0d8807f774031
  | 7, 6 => 0xb3dc40a1b3c0bc14b398956eb33ac233b2df2d80b2de4f3db2c8b96bb2b7c11cb218955db1beba0eb17be717b1677c5eb099d506b07466e9b023b70caf489187aec08c48aea20834addb032bad89a750ac8a265fac52b293ac31101aac20fa32ac013418abea5b09ab54ddfdab1a4f76aa6898b7a99f7a84a9597478a8d2b317a8aaf6fea89574a1a8564541a84eb3eaa82e5aaba80d0559a73b2015a68b9523a6750e55a610798ba5c41861a4d64457a4a713dea46f8489a44f2b4aa4283406a2939595a1dd5d1fa18251f9a13bc272a11191f4a0d8e4b1a07ca7059ed1e51f9eb466349e9479cc9e6d15b19df8ec069dede79d9d65f69e9c1ba3339c037129
  | 7, 7 => 0xc947e251c945605bc926dd4dc8975266c80901c9c7bf2e41c7a5d554c72e71cbc70e0684c70007e1c6a3567dc671ebdfc647bb61c5c8edd4c577fa23c56630fac5464492c53766f3c522a6e1c45af3f8c3517098c320d880c306eabcc2ac82fec2931cfdc25b0dedc1c394afc07bc497c05b6139bffec577bfba1f23bf6be1c4bf5a0d45bf41bad7bf153675bf1129d9beb560e8bdf5c6fdbd90129cbcdf5780bbe8538dbbb7422eb9ff00ceb9aea48ab89a4bd5b864182bb808df0cb7df36a2b7c9a695b7ae08a2b7a1f54db777c4cfb710088cb678c9cab6595b28b5ffd66bb5c738d6b5b23738b5498d28b5422f97b4e29900b4cd11d0b467a2b8b45d2689
  | 7, 8 => 0xe4cb9d88e4a791c3e488179fe47ff537e3f6a68ee38016cee2ad2a9ae2117342e123dac1e06a6c77e02ea024dfc789acdfc005fcdf186f9bdf0e1470dedfcd84dec3a153de865fe5de847412de6b731ade2370f6dd9a94bddcd3cf97dc30fcfadbf05411dad51e53da4616aed9ec8cf9d8101a64d74b9fccd72e01d5d72631afd6a77814d63535bcd60f97a1d5669d3bd5253127d4f474f5d4a25d6ad45bf9d8d43ee6d4d30e7a80d15acd80d130158dd1154594d0e38d0bd07cca77d06dac55d051454ad02833bacfa81127cf007eb0ced50b03ce5a0111ce143b7dcddbf9b7cbb32b5bcb48cbdbcb214f4fcab28e00ca9be243ca15c894c9eeb97dc9c08c47
  | 7, 9 => 0xfff47b90ffd7375effd52eb8ff005d0efe3e28e3fdcdb680fd903369fd28e004fd0886c5fcb67ba4fc7af243fc45edc6fbdf11d5fb0dc49efaa1a808f9f5ce4cf98bb4baf9632c00f920c278f8db926ff85763bff777cc50f72e953df5c9ffdaf58126c1f55246cef494a606f48dc47df481db33f45e0903f3991c26f35e7998f264f621f209b1aff19545e5f0efa983f0af8180f0804fb8f07ed9a2f0759afdef1f004cee221b87edb1d2a7ecb31947ecb0f16cec7ab89aebc76511eb7d6d97ea86bbddea4e01d6e9d2a346e9a9c4c8e8da51a7e891a65ce7bdd7efe7876fb1e7735b37e668c321e6377d56e53bde67
  | 8, 0 => 0x1f1de2f31de7d8d11cf51ab41cca14431bfa5e071aea0a4d1a8a871e1a300a051959fc7a191da05117beeb92179e92531795e897165c071915ecdf7b15dc6f6415c9f8f41526407d143b447a1430f74d1383d228127e08431203cd3d11f56dd8118dea88113370610f0eb80d0e76db430e6d5e210dcb36fc0d4abfac0c0d30c80c041ed40bfe0a830bec28f30a944c7d0a6e173a0a39349c09b19a3509362f250933bcb008f35af2089092cb0833f08108194032069910f8068a02260630f1ee05a2ea15056d361b04d926380449746d03c2c1ef0335e21d02364b0c0207384501f78271019a688e01203cb5011ae94c00e490f200e34df100ddf2a300be36b1
  | 8, 1 => 0x3eaffdf93e8e344a3e70b6583dcb64ed3d421e443cecc7523c5a87423c4fa66a3ab903833a93fdb63a91b27438e1339038b598033794f8c7378e462f36b8da2f36703f8935758c3a353ad8eb351f28e734f24128345e83af33c8c07d3396ca9332f7a62632a656e6326090e231cd2cc23011811f2ecb0af82e8161812e4d59812dc41f762dbc729b2d85324f2d0125432c54b4db2bf00e342b6edaf12adb030f2a709c152a4383fa29c14690298a64c928e43b1e281f543527b71d74279ec662277001772629e4ba254a64ef25050bbd24ebbc022406283b23c8f7f12337f35b2287bfa0224ab559224177ba2197367120d44a15209f6777207832041f6c42e5
  | 8, 2 => 0x6256236e61437d3a611f4c9560e28372607f220d5f0070025e76f40d5e48a0085e46c38d5e10b92b5d9313835d220a4f5cd9d4965b642e405b104e755a85d80d5a3189ca58f33c3358afec95586cdc5d5843cc145783654a5709eed657071c3856bc14ea55ce8c7e55ca6f1f555817c95530597054b7c9be549db7245497707f547a381d53a138d552f4ce405288adbf5259d3f651b693ab5146eedb4fd860234f47666b4efcab694ef8d9b44d654bd94d1f0d0a4beff0934b8bd0864b3b30b148729a8747eda46b47aa86504729fcca4719203d46710d20460f73274464ac9d43cc3180431145a443007ac441a5e61041270551404f1c0b404bf1993ff68f7c
  | 8, 3 => 0x7d502ff17c5139427bf5a68f7be224367b6994847b4f81ea7b34b1e67b0689127b0410d47ad9d9d47a7d51517a0189a8796cd8a379413ee278684b4e77b1e1af7761408c775fe21d76f5200b769239d87656ba3b75f5267075ae762f75a3384475799391744b2fc673f5bfea73691db5716e180b7159ccc070c409cc709f29e06ffb47d66ff842d26fdeeb236f596f0e6efb5b9c6ee24f846ecbe70b6e9f6f316db13d6a6d7021b16d3d86646c9dac1a6c5c61f96c2af9786b7a3fad6a7dfc466990f250698745fb696c7d4d6905f1de670c27f96673a3f36633c4bb658d4dec653f83766524127764fe0ced64720474640b0b2163e0daa363ce40ab632cf898
  | 8, 4 => 0x9a1ae87b99f3538199e605dd9980045f99563c29980b978696d0746a95af21c395a5e402942285489403e07a93ef512a93ed392e92e0a5cc92b76c1d92271bc392251e7690bdf7529036465c8fd5b8278e6174548dfc005e8dbb17a38d7050208d2c92838cf5db518ca08ee28c564a1f8bd5dd3d8a087668898adeb087d44ae6878f7c00878bfb77873abcfc86ca8c49869920c385d3a58185d2e5c485618e7784bd3283847d64f58451120283a757a583a44de08379858d82912c5381825f16815d8ac980f8674380c50fac80bf2f2980808c41805cdfa17fecd8c47fd0a08c7f4e6f717e439ce07e29734e7df89e587ddf8e827dbe67387d7af2fe7d5434c9
  | 8, 5 => 0xbd24942abceb6dddbcb2b5c1bc493651bbe65413bbaadb1ebb055daaba15e17db94a71c2b903213fb8d96746b8a6039ab873dd03b7f3667ab7304f88b6e81122b3a73663b34f9867b2eae545b270e6dfb229dd29b1c03c6db0ba412eb07cfb78afc8a233af86cb7baec60e88ad50cfe1ad2b887faccc7517accbe886ac905a35ac857047ac03c689aba72f48ab2cfff0aa913bfaaa8f5ebaa9dcb0daa995736ea8c21fe0a8249728a7d6ccb2a7b45779a787170ba776da72a7451c10a741f7d4a7325707a6c36e48a69ea38aa4219285a22ad984a1f93924a0c71ed7a01ea3699f7083209efa078e9ea809f79e7fde839e2ebeaa9d31aa1e9c702a6a9a352d20
  | 8, 6 => 0xdd2676c2dcae7700db9cc1d4db78bcafdb22e5a3da67937eda5b0236da3e4308da3bba91d8a178c2d76b586dd7575791d70629ebd6d9413cd5e9f6c8d5a17579d56e1b5dd51ac2fbd4950c5cd4029aa7d3c19d67d3360f72d2ef6187d2cc32a8d220727dd12c9509d11b6374cf2bfc21cf1ff9efcee4c0d7ce88a557cdfdc547cd80cb62cd75390ecd087d4bcb4cccc0caa8a944ca67492fc9eeb97dc9d4a6e3c95ae30ec93813c2c894752ec88e04d1c8056c20c78e6c5ac74fc98cc749d4ecc665ab70c625c1e1c5abd254c4fea445c4c3a943c4339b28c401c7bcc28895cfc2838668c24a4dcbc1a17268c1162fb5beaa9bedbe91d0bebe46a967bd29a123
  | 8, 7 => 0xf8213c27f7e6f7f4f6b1a46cf6434feef5fbff6bf5d284e5f5b77c00f523c883f52384d6f50052a3f4ea3e47f4d53b27f412b20ef3f7ad9df3b5d1abf3481209f2d2750bf2721ab8f19e7e90f1585dc2f110d2ecf0cb414af00f0daaef463ff4ef3b14b5eea3c862ee43f5cfedaeb856ed4cb68ced407379ec5c9ccaec49cb77eb6ceaeaea52f08fe93f53c7e8f8b3cbe8a00d74e7b46f4be7919837e78a1a26e7484ecae6c9add1e6b6c017e690bc7fe682d354e5dfbd34e5b9d19ce548998ee5439b84e4b34988e3e7eb29e3db6be9e3bc4c74e2b31bb3e2747623e2699555e1daa23be052c65fdffc3c88dff6d8e6dfdc66f4df752a01df4c7c1bdd836026
  | 8, 8 => 0xff3f6627ff1600c5fea82cddfe1aa226fdcbb131fdae81a5fcfd74c7fbd7cab9fb443382fb0a9540fad91c3efa3b72c5fa227f4ffa15893b
  | 9, 0 => 0xfbb07c3ff98822dedec9a6b6d54d50f2d292fa8ecd3d5fe9cd087d4bb2f317faaa83b7faaa179779a68b9523a31aba409222e770904481bd7b9511f56992b6f763e0daa3586cdc5d3f2081f1343d60ba31caa44b2efa42271bc284e219d9378515d5932113753dcd0ebf39420a79ceff
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x84218a6180801082108080000000003cc52548301ac210849808004031080f10a82a2603884310d3010000084080470c1320c0718c42026020032081202c421886980c158c404c07828629860388530c1301e8292a41808198c404c0710a61826020000108100e8292a4180f10c1320c0590ac1826038c56101301000008408074149520c0630a618260200001081000d218a6180c70c9320c06a0c62a26020000108100
  | 6, 1 => 0xac21886980e1188404c059042a986035c324c83018e19264180800803208080c8629860200304c82028ca18a61808000042040230a6182603086310930105318809808090c530c06a0c42a26034c018c8301c2298609808010821080b08ac2026020000108100ac21084980f414d530c0710a618260200300c420264298011808008021080a30a6182602c83254c30164312a61808008410080f108621a6038c42109301
  | 6, 2 => 0xa619009180c314c434c0610c62126034c068c8301ac21084980d418c544c06b8c62026038c42109301c630880980d4188544c043cc6202602c8560c93016423064980c2158424c06b08421260388530c13016423064980c3158314c040042210405d0525483016429884180d318c404c0400841904050c6210d30100000840803210c420c042cc6202602c8460c930182a18a6180800c830080a30a6182603c85354c301
  | 6, 3 => 0x10c5610d30100190841013201a530c0710a82a260318530c13010f218a6180e210c434c0798a4a906020a4314c3018431880980800c842080b10a61826020000090100ac31080980c218c424c0710a82a2603d052548301
  | 7, 0 => 0x2b0429008000032040800ac212402000000000100298841008000000000000000000000000000000000040910080000000004008c182402000390d2010019264100800c104880400000000060000000001000008408100000000010000018820400621012010000084081800000484040000000002004314c2010021a031008000000000c00092a2402000010810300298609008000202880400000000040000000000
  | 7, 1 => 0x82081800d82148040000000000000010410300320a69008000a01880400c62a24020000000000003106090080188544804000001c20600560c92010001c0910080159038804008410840400460c920100292a41008009903880400000142060000000001003108690080002320804000021020400000000030001c05100800d821480400ac202402000000000000310809008000000000400000000020000012102
  | 7, 2 => 0x2c0910080000000004000b2a240200018c8201003086090080158324804008281440200324c820100230649008008101880400862984020000084102002b06290080158304804000901c4020000006103000140b100800000000040000210200000000000100024031008000001840c000000000000631012010000003081000c90088040000000000000380a2010031884900800000000000000210204000000e103
  | 7, 3 => 0x30042900800c90188040000014204000000000100000840810000a4048040005298402000641220100000070818014c304804008621a40200000000030000084081000000084080082824402000580220100292a41008011830480400a6190402000000610200218011008000e320804000b182402000281220100310a8900801190388040000000000000000610300102071008000003840c00ac81c4020054151201
  | 7, 4 => 0x318809008001601880400ac81c402000080e2010021803100800990388040000000006000000e10200000000018000201880400a6004402000000000000000000000000024040000a6182402006414920100310809008000004840c000b0044020000000001002b042900800124048040000004204003240e20100298091008015842480400a62a240200324c820100000010810000001840400861904020064145201
  | 7, 5 => 0x29aa610080158434804008c182402000580a20100310a69008000004840c008618a40200000000010021084900801195308040000000002000080620100318809008000042040c00c621240200000000000000000000000000000000000024204000580e2010010a641008000001840c0000014202004314c201002180710080000054408000010820600530c820100232071008000000000400001902040062151201
  | 7, 6 => 0xa8810014c02880400ac21a40200000c8102000000508080085008804000021020600059012010000000000800000000080000188206000000e10300318a8900800000000000000210200000000000000000840810001a530804000700c402000394c201000148090080000000004000b024402004210920100000620818000031040c00a600c4020000000000000000000100016414804008620a4020000949201
  | 7, 7 => 0x80158324804008c192402000090920100004071008000021040c000010820600000000010031086900800002104080000000000000290d2010029880900800000000000000000000000080620100000000010014903880400ac202402000000000000210641008000032040800c8292402006310120100000090808014901880400a6024402000380620100000000000010842480400609904020053105201
  | 7, 8 => 0x2b060900801583148040000298202000000000100004841008000003840c00ac21a402000000000100000a60808018c524804000000000600000c01020000084081000000000040000108206000000000100000000008018c4048040000000008002140e201002b2071008000000840c000d202402000000610300000000008000000000c00000000000000000003000000000000000000004000921a40200620c1201
  | 7, 9 => 0x190091008010c43480400ac10a4020000040103002100310080158424804004082440200000000010000000001000c8324808000001420600000c8102002988090080000000000000002a2040061101201000346410080000320408000510240200530c120100132091008000e42480400ac10a40200541512010002405100800d80588040003212402000694c2010001c03100800c932080400000000000005901201
  | 7, 10 => 0x298869008000000000000c621240200000c810200014011008015903880400648244020046085201000000908180188304804000000c204000000000100310a8900801590388040000014204000000000300000000008000003840800000000040000000001000146490080158424804000000c2040000000003000000508180000008408000721040200000000020002c869008000000000c00c42024020000006102
  | 7, 11 => 0x2c409008000021040800a82a2402000000000100320a4900800d805880400000000060000000001000000000100184404804000000000000000d41030002c091008000041040c000021020600000c410300000840818018c40480400ac1824020063109201000040910080002544804008c182402000580a201000348610080190524804006c024402004300a20100000050810018c524804008c81c402000000e102
  | 7, 12 => 0x40310080000200408006482c4020003812201002a20710080000320408006080c402000000000100320a4900800000000000000210204000000000000000840810000604880400a880c40200530122010001407100800004304080000014202000000210300004071008000000000c006c10a402006210d20100014031008018c54480400a601440200058c8201000000508180000000000000d2984020000000000
  | 7, 13 => 0x18c404804000500c402004310d201000040510080000048408008420240200530c12010000005080800000000040000004206006254c2010002c01100801495208040003024402004608520100000860810000a52480400000000000000084103000040710080000048408008c814402004608520100000000018000042040c00a619040200038c120100014031008010c5308040040a984020000000000
  | 7, 14 => 0x2b0809008001a5308040000210204000380620100230629008014c00880400c428a4020000108103000000000000099038804000510a402000010810200004091008011830480400ac21a402000000000200000000008000000840c0000014206000080e201000000000080000038408000018820600000000000000000001800c9530804000002420200000000000020a011008000042040c008602c4020052412201
  | 7, 15 => 0xe0288040000000004000000000100318a49008000031040800001882040036085201000002a081800160388040000000000000010410300000820818014c3208040000000000000280620100318a89008000042040c0000000000000000a10200190841010001601880400c418240200000000000000000000000000000040086298402000000210200310a89008010c43480400428244020000000004
  | 7, 16 => 0x310609008000a4208040000000004000000000100000000018000e4048040000188204000394c2010000000000800165248040000000002000000000100202031008018c40480400a600c402000490920100218a61008000001840c000000000200038122010002c031008000041040c0000014206005354c2010021084900801050388040003024402000290920100000640810000000000400000242020062101201
  | 7, 17 => 0x30810014c00880400ac202402000000a101000000000000000000004000000000200560c120100000070810014c524804000002420600620c520100000000000000005440800002182040000000000002b080900800d802880400001a8206002141620100000000010018c5248040000000002005300620100024841008000000000400ac81c402004310d20100302861008001600880400000000020052548201
  | 7, 18 => 0x310869008000e404804008c10a402000008410200210849008000000000000000000060000000002000000508100002434804008080c40200000000000002c8490080000048404000b01c40200530c820100000000008014c3208040042a9840200560c9201000000708100118324804000b00c4020000006101002a0a89008014c32080400c421a4020000015102001b00b1008000000000000000000020062101201
  | 7, 19 => 0x18205100800000000040000024204004314c20100000000008011821480400000000020002812201002a2051008010540480400a6212402000010810200000640810000e530804000b21040200430c82010021884100800c932080400000a8206000000210300000000000015831480400a600c402000010c1020023064900800000284080000024206005354c201
  | 8, 0 => 0xa6080800000584040000212202000000000300000010808000000840c0000000000000000000000000a6080800000000080000000006000000000300000a2880800000384080000014204000000000100000a808080000424404000000000600000000030000000001800000000040000000006000000000000000030808000000000c000002c2020000012103000000000100000000008000000c2040000041101
  | 8, 1 => 0x54408000000c20200000021010000001080800000000080000000002000000000000000a608080000048404000002420200000000010000000001800000000000000014202000010410300000000008000000000c000000000000000811010000086081000000084040000014202000000610100000000008000000000c000001c204000010810300000808808000000000c000002a2040000000003
  | 8, 2 => 0x800000000080000000006000000000300000a80808000053040400000000020000101101000000908100000104404000001c20400000000020000007080800000000080000000006000000000000000208808000003840400000242040000006101000000000100000018408000001c20200000000030000060880800000184040000000002000000000000000070808000002840c000020a2020000000000
  | 8, 3 => 0x64081000000000040000024202000008510100000070808000000000c00000000040000000003000000000080000018408000002c202000000210300000050808000004840400000000060000002103000000b080800000000080000000004000010110100000000000000052440400002a22020000085101000000000100000420408000001c2020000000002000000000000000514404000000c2020000000002
  | 8, 4 => 0x50810000000000800000142020000006103000000000000000530404000001c2040000149101000000508180000028404000029a2020000000000000000508180000008404000000c20400000000030000009081000005304040000004202000010510100000030818000000000c0000102202000000000100000a6080800005404040000000002000000000300000000018000003840800000000060000000000
  | 8, 5 => 0x708080000058404000001c2040000000002000000a88100000048408000000c20200000c1101000000908080000038404000000000400000161010000000000000000184080000292202000000000300000030808000000840400000242020000002101000000708180000000004000000420200000000030000000000800004204080000000004000010c10100000860808000004840400001922020000000001
  | 8, 6 => 0x484080000000004000000e1010000001080800003204080000000000000014c101000000000080000038404000021a2020000151101000008408100000008404000000c202000014c10100000030808000002840400000142040000000000000000708080000000008000002c20200000021020000000001000004204040000000004000000a10100000000018000000000400002022020000006101
  | 8, 7 => 0xa2880800000084040000000000000010c101000000908080000324404000001c20600000000020000005080800005404040000000006000010d10100000a68808000021040c00000000000000000001000000b0808000003840400000242060000000003000000000080000104404000001420200000c110100000030818000000000c0000000006000001610100000010818000032040400000000040000000003
  | 8, 8 => 0xa08808000000000c000001420200000000020000082880800003144040000188206000000e10100000a60808000000000800002102060000015102000008088080000048404000001c202000000610100000000008000003840c0000298202000001210100000a088080000000000000001c20200000121020000000000000002144040000210202000000210100000000010000002840400000000060000108102
  | 8, 9 => 0xb0808000031440400000242060000000002000000000080000320404000000000400001051010000000001800003204040000292202000010d10100000000018000000000c000001c20200000000010000007080800000084080000212202000000000000000000010000000000c00000000060000000000000008408100000048404000000000000000000020000084080800005204040000192202000000a103
  | 8, 10 => 0x6288080000028408000002c2020000015102000008608080000000004000001c20600001491010000000000000000084080000000004000000e1030000005080800005304040000000000000010810300000a088080000008404000001c2020000006103000000b0808000001840c0000202202000014d101000000b080800002044040000000006000000000100000000010000000000000000242020000015102
  | 8, 11 => 0xa6080800000484040000108204000000000100000050808000000000c000002a204000014c101000000308080000530404000000000600000121010000000000000004244040000014202000010910100000000000000000000400000142020000000000000000000180000000008000029020200000c4102000000b08080000530404000000000400000c11010000000001000005304040000024202000000a101
  | 8, 12 => 0x180000008404000000c2020000002102000006488080000430404000002420200000c910100000a408080000000004000010a20200000121030000009080800002044040000000000000001210100000090818000000000c0000102202000000610100000a888080000028404000001c204000000000300000000010000002840400000242020000000001000000000100000544404000000c204000000e101
  | 8, 13 => 0x90808000001840c000002c202000000000100000050818000000000000002102020000006102000000508080000000008000001420200000161010000000001000000000080000210206000000000300000090818000000000c000000000200000c11010000084081800000000080000000004000000000300000000000000000000c0000190202000000a10200000000008000000000000000000000000016101
  | 8, 14 => 0x84081800000000080000202202000014c101000000b080800000084040000014202000010c101000000108180000000000000002c20200000c810100000000018000000000c0000014204000000000100000a8880800005304040000000002000000e101000000108080000048408000021a202000000e103000000108100000058404000000c2020000012101000000000080000000008000000000000000c8101
  | 8, 15 => 0x584040000014204000000610100000a6080800004344040000282202000000e10100000840810000000000c0000024202000000000200000a60808000000000800000000040000000003000000108100000000008000020a2020000000000000000000100000000004000021020400000851010000005080800005344040000000002000014c10100000090808000000000c00002102020000000000
  | 8, 16 => 0x290202000000a101000000b080800000384040000000006000000a10300000a288080000058404000000000400000c5101000000000180000018404000001c2020000000003
  | 9, 0 => 0x18000000000c000000000200000000010000000000800000000040000000006000000000200000000008000000000c0000000002000000000200000000010000000000400000000040000000001000000000080000000008000000000200000000030000000000800000000040000000002000000000100000000010000000000400000000020000000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 1 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 41 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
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
private theorem z6 : ∀ i, 0 ≤ i → i < 112 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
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
private theorem z7_624 : ∀ i, 624 ≤ i → i < 637 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 624 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 637 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624))))))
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
private theorem z8_224 : ∀ i, 224 ≤ i → i < 240 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_240 : ∀ i, 240 ≤ i → i < 256 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_256 : ∀ i, 256 ≤ i → i < 272 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_272 : ∀ i, 272 ≤ i → i < 288 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_288 : ∀ i, 288 ≤ i → i < 304 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_304 : ∀ i, 304 ≤ i → i < 320 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_320 : ∀ i, 320 ≤ i → i < 336 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_336 : ∀ i, 336 ≤ i → i < 352 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_352 : ∀ i, 352 ≤ i → i < 368 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_368 : ∀ i, 368 ≤ i → i < 384 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_384 : ∀ i, 384 ≤ i → i < 400 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_400 : ∀ i, 400 ≤ i → i < 416 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_416 : ∀ i, 416 ≤ i → i < 432 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_432 : ∀ i, 432 ≤ i → i < 448 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_448 : ∀ i, 448 ≤ i → i < 456 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 448 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 456 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 z8_384)) (range_split (range_split z8_400 z8_416) (range_split z8_432 z8_448)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 33 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 33 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (4441187814106270287256290356450785143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [7, 11]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [14, 1]⟩, ⟨.and, [12, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_96888__k11_aux

theorem PEqualNP.Outside.V_meta_96888__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441187814106270287256290356450785143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4441187814106270287256290356450785143 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_96888__k11_aux.upper, PEqualNP.Outside.V_meta_96888__k11_aux.lower⟩
