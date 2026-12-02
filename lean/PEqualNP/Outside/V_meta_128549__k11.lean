import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128549__k11_aux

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

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0fcc0f
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_26 : Nat := 0x5050505
def goal_26 : Nat := 0x33ccff0033ccff0033ccff0033ccff0033ccff0033ccff0033ccff0033ccff
def roots_26 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0x330033ccffccff00330033ccffccff00330033ccffccff00330033ccffccff
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x83830f0f83830f0f83830f0f83830f0f83830f0f83830f0f83830f0f83830f0f
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x8833ccff8833ccff8833ccff8833ccff8833ccff8833ccff8833ccff8833ccff
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0x3cc0f0003cc0f0003cc0f0003cc0f0003cc0f0003cc0f0003cc0f0003cc0f
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0x3300330033ccff003300330033ccff003300330033ccff003300330033ccff
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x88338833ccffccff88338833ccffccff88338833ccffccff88338833ccffccff
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x30003cc0fcc0f00030003cc0fcc0f00030003cc0fcc0f00030003cc0fcc0f
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x8883cc0f8883cc0f8883cc0f8883cc0f8883cc0f8883cc0f8883cc0f8883cc0f
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x88038803cc0fcc0f88038803cc0fcc0f88038803cc0fcc0f88038803cc0fcc0f
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x8383030383830f0f8383030383830f0f8383030383830f0f8383030383830f0f
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x883388338833ccff883388338833ccff883388338833ccff883388338833ccff
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x300030003cc0f000300030003cc0f000300030003cc0f000300030003cc0f
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x888388038883cc0f888388038883cc0f888388038883cc0f888388038883cc0f
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_14
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (6, 2), (6, 14), (8, 10), (12, 14)]
def r1sG : List Nat := [4, 8, 6, 6, 8, 12]
def r2sG : List Nat := [0, 0, 2, 14, 10, 14]
def mpG : Nat := 0x3f
def pool6G : List Nat := [6622940233728]
def xsM : List Nat := roots_14.map (· &&& dom_14)
def goalM : Nat := goal_14 &&& dom_14
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x1d70052f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154028284444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 15 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x32b4c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38a3c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_14 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_14 goalM u ys) : RunD dom_14 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_14 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_14 roots_14 goal_14 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_14 goal_14 := by
    have h0 : isConstB dom_14 goal_14 = false := by decide +kernel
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

end S_14

theorem low_14 : Lower dom_14 roots_14 goal_14 4 := S_14.noCircuit

namespace S_26
def pairsG : List (Nat × Nat) := [(8, 0), (18, 2), (8, 10), (26, 10), (18, 16), (24, 16)]
def r1sG : List Nat := [8, 18, 8, 26, 18, 24]
def r2sG : List Nat := [0, 2, 10, 10, 16, 16]
def mpG : Nat := 0x3f
def pool6G : List Nat := [28699407679488]
def xsM : List Nat := roots_26.map (· &&& dom_26)
def goalM : Nat := goal_26 &&& dom_26
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfd2159abe6e92260db5482f2ac2987b7889112a078668e32
  | 4, 0 => 0x78668e32
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80800000001414028002d040504202020341400028002804040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8e6463429a80d166883
  | 4, 0, 0 => 0x883
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 27 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x6854bf97ab5a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfccec7030e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 4 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_26 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_26 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_26 goalM u ys) : RunD dom_26 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_26 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_26 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_26 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_26 roots_26 goal_26 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_26 goal_26 := by
    have h0 : isConstB dom_26 goal_26 = false := by decide +kernel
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

end S_26

theorem low_26 : Lower dom_26 roots_26 goal_26 5 := S_26.noCircuit

def isoMv_42 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_42 : Lower dom_42 roots_42 goal_42 5 :=
  lower_iso isoMv_42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26

namespace S_23
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (6, 2), (18, 2), (7, 3), (19, 3), (7, 23), (18, 16), (20, 16), (19, 17), (21, 17), (19, 23), (21, 23), (22, 23)]
def r1sG : List Nat := [4, 5, 6, 18, 7, 19, 7, 18, 20, 19, 21, 19, 21, 22]
def r2sG : List Nat := [0, 1, 2, 2, 3, 3, 23, 16, 16, 17, 17, 23, 23, 23]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa0f62b01939497ab834a1de5718561cc6f659468424e9f0d13f46cee
  | 4, 0 => 0xb98739f5a0f62b01947df1398a1670c087f6a35c5adfae01435130c22c857be2
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300ffaa00aa0f000f550055a000a0f000f0cc0000880088
  | 0, 1 => 0xffff0000cc00cc880000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2163218326731653214321332103
  | 4, 0, 0 => 0xa29640216329164a9654a2944a2934296b4a2904
  | 5, 0, 0 => 0xa2964
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x555de722aa218d514b557aaa0a70
  | 0, 1 => 0x15ffa8abf0a20
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1effe721efc18de103840e103870
  | 0, 1 => 0xfffc0e1f3840
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 6 := by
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

theorem low_23 : Lower dom_23 roots_23 goal_23 6 := S_23.noCircuit

namespace S_27
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (18, 2), (19, 3), (8, 10), (9, 11), (26, 10), (18, 16), (24, 16), (19, 17), (25, 17), (19, 27), (25, 27), (26, 27)]
def r1sG : List Nat := [8, 9, 18, 19, 8, 9, 26, 18, 24, 19, 25, 19, 25, 26]
def r2sG : List Nat := [0, 1, 2, 3, 10, 11, 10, 16, 16, 17, 17, 27, 27, 27]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [20972644073472]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 2
  | 4 => 21
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb20c9ca2133e211c
  | 4, 0 => 0xf72357e0d8d7dd0cd8a4eab8cb9141e89ad1e5af99175d73989f25a896a2f66568c3aab465f1de7163db36225854dc5a53f91fdd49091f0e3c2c073424ecb6e621b3afde1ae1bc3606d8a0f2051e18b604c059f7
  | 5, 0 => 0xfe59022bdfc18511de06fcd59dfa85c59d824dfa7ca810b76a5fbd6e5ca6efbe551e2d114dec476039a0613537e5d8f91a9db4f6
  | 6, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000ff0f0303f000f00a0a0a0ac0c0c0cf0f0000b000b003030303
  | 0, 1 => 0xc000c00a0a0f0fc0c0c00f0f0f00f0000000000c0c0000f0fc0c0000
  | 0, 2 => 0xf0c0000f0f0c0c3030f0fa0f0a0fb0b0b0bf0c0f0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x430988203
  | 4, 0, 0 => 0x2a0804a1504411472428c93431480410e474116204141e442a1e441146e4115a4462c64428c8a4190e941a0874314644
  | 4, 0, 1 => 0x114714a9464428dc94110074290094
  | 5, 0, 0 => 0x114804114644a88a34114451900b4114645114643a804321d04558c8a28146451146f2280a32250051a088c114645
  | 6, 0, 0 => 0x114644
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x2a33fffd5cde2aab33fcc54cd533
  | 0, 1 => 0x8101e3bab33fffd50000000ceacc
  | 0, 2 => 0xff33fcc54cdeae7ceffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1e3ff83e1c3e2ae1f3f80e080783
  | 0, 1 => 0xe1c3e7fe1c3ff0e00007c01ff800
  | 0, 2 => 0xe003ffc1ffffaffeaf87c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 25
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf27bfa63d4409171d2860935c1bc9e2ac00215eeb4d3600f9d277db198f932678e6c8a8f8debeb8486753f2066e2a6e95dad2e565d2c8f4b5bf2a61a5b72070f5128d93e4f91bb574d49a4ad336c73a72265cf4c21e530411b9f7aa40d9cccbc04ffedaa
  | 5, 0 => 0xe0c836d4c60a764cc1344ad2c0b3abc79d277db17ce430df6a603d9837c7aded256ff9442543baa60650cdc405d02eb9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x411000a10080100021000000006100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8e32500ac8d964a448
  | 5, 0 => 0x249249249
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 7 := S_27.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (6, 2), (18, 2), (6, 14), (8, 10), (26, 10), (12, 14), (30, 14), (18, 16), (20, 16), (24, 16)]
def r1sG : List Nat := [4, 8, 6, 18, 6, 8, 26, 12, 30, 18, 20, 24]
def r2sG : List Nat := [0, 0, 2, 2, 14, 10, 10, 14, 14, 16, 16, 16]
def mpG : Nat := 0xfff
def pool6G : List Nat := [33114701168640]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 2
  | 4 => 19
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xbe77d82a6775c762
  | 4, 0 => 0xe9564709e113921ddd7fd24dd3935756c65ecb5ac4e6c204c0dd450ab7b23608a1ef465563a7ba1b61c2f0b0601c8662536ae5e93f3835163481e315322ed3843203a91a22c5299419039664
  | 5, 0 => 0xecbe9476e7827bf7de11ff24c84f0f71bb1a83755afd4e8e58637236571d9d083c68d64536e74ff5268f6411
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa01414141408888888c44400008800880155540002aa82aa844444400
  | 0, 1 => 0xaa00ab551155100002222000500050000aaab51415142222222255551111
  | 0, 2 => 0x2aaaa22255555500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x241988203
  | 4, 0, 0 => 0x118af41052f439885480829409d244104e54325eb4138c343992d411d2c4398ab439883441cc9409d2b411d49441cc54
  | 4, 0, 1 => 0x3248f410523411cc04
  | 5, 0, 0 => 0x464bd047324aa0399244008e62a00413a504e3992a03992b411cc91a88e64bd6023992b111cc95
  | 6, 0, 0 => 0x11cc94
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x9e2595ca3348140f48df7348
  | 0, 1 => 0x61dbfe0142080b75d535cfeb
  | 0, 2 => 0xf5cfea
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1f0190e030001f0e001f01f0
  | 0, 1 => 0xe0f1fc1fce0f1ff1f01fce03
  | 0, 2 => 0xffcff0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 13
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91b8ae3f5eaa01aa0c943eba596813f2855ccfaaa03bc70fa536ae4fe335423dd424531d1e0ae0a10a03f3aa1e0064d8c9
  | 5, 0 => 0xe374b20ee17a4c91c9b6fb73bc639874aeb30c78ad69f779a757d74d8f1068278908f2204f93a7ba4f658861360efcfa
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x801000210006100000000a10000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2763400200
  | 5, 0 => 0x482482482
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_26 roots_26 5 s ws hint
  | 1 => checkCutEntry dom_14 roots_14 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_26 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 7 := by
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

theorem low_30 : Lower dom_30 roots_30 goal_30 7 := S_30.noCircuit

theorem low_58 : Lower dom_58 roots_58 goal_58 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x505000005050000, 2, 18)] (by decide +kernel) (by decide +kernel) low_42

def isoMv_43 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_43 : Lower dom_43 roots_43 goal_43 7 :=
  lower_iso isoMv_43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def isoMv_46 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_46 : Lower dom_46 roots_46 goal_46 7 :=
  lower_iso isoMv_46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30

namespace S_31
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (5, 1), (9, 1), (6, 2), (18, 2), (7, 3), (19, 3), (6, 14), (7, 15), (7, 23), (8, 10), (9, 11), (26, 10), (12, 14), (13, 15), (30, 14), (18, 16), (20, 16), (24, 16), (19, 17), (21, 17), (25, 17), (19, 23), (19, 27), (21, 23), (22, 23), (25, 27), (26, 27), (29, 31), (30, 31)]
def r1sG : List Nat := [4, 8, 5, 9, 6, 18, 7, 19, 6, 7, 7, 8, 9, 26, 12, 13, 30, 18, 20, 24, 19, 21, 25, 19, 19, 21, 22, 25, 26, 29, 30]
def r2sG : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 14, 15, 23, 10, 11, 10, 14, 15, 14, 16, 16, 16, 17, 17, 17, 23, 27, 23, 23, 27, 27, 31, 31]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [32010877796352]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 81
  | 6 => 65
  | 7 => 11
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x38b3f754
  | 4, 0 => 0xdb18ebc6d53c3910a653daf382a6f8b44996b7a52fcc5f7506d78fbc
  | 5, 0 => 0xc0d1327cc01e401fb73c506bb00ac050ae667b6fa93c842ea91a4bfda8398eada6d1576fa1ddfb089d6c43149d038b409a66080996ebc9059660d90095b6fd7c94d72f74938114078f7434a48f1215608cf61d6985a849fb80a2d5e27f5b50877cbac1a779ec51b0797a34a377a37130758401ad749441e2702f84756ba8f3486a5444dd68f51cd56634b863612db62360af2ed95bbe14c25aee2a8958dbdd6457ad9d8555d6da12521e8eae5009f51d4c72cea848b8cf6540af1fc63ab712ba3474b2fa2751080d250bed2621394f361fb5ca211cb82c3b1b7086091aadf19119583d2b18ea7b9c15004ce412a81bdc114e335d0fac5deb03eb950e031214e2
  | 5, 1 => 0xff59ec73fdfac46bfdf81acbfc91a437f333b5c6f058a1e5ed1814e1e2ec858ae29dc99adc6c14dfdc56bdeed23153e7d033128dce8c0ac7cb4b7dc3c51bba08c10e65f5
  | 6, 0 => 0xfd9f3052fb03fd2ff5573c97f51082ecefbbfc50ecfb3426ec7b6f4cebdd5816e9a3dbc4e2ec858ad6950074d36f260fd0e62d29cf966cf8ba91efa4b3b327cfb1ed5575af19960ba91a4bfda1626ca69ff48b65992a284c941bf36191c7c61d8f7434a48c33a7a08a5ce42d840e858a7ffaa54e7f95d58878a547bc75c4b54d6ca48cbc62c15b695e711a685e2e0e305c95324f57f58c90573d8064503dad394d7085b74ad7f59e472e25f744ab08dc3fd137863e4f75373ac89b3139a9873233d80d653333773130b117c62e71161b2c90cafa27b9bfe11e69702e1463a74f130479591288ee2a1070a54c0b7072e208669b7e031214e201e6216f00dfd255
  | 6, 1 => 0xffd187de
  | 7, 0 => 0xea902df2e39fa026b41bdfa3aacb8ff092b4184b7f5dffb96f4ea54c62f72036258c480e1e29e5df0c5cc510
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00f0f0f0f0ffff0000aaaaaaaa000f000ffff0fff0cccccc00aaaaffff
  | 0, 1 => 0xffff333333333333ffffff00cccccccccccc33330000fffffff00000333333ff
  | 0, 2 => 0xffccff00ff33ff333333ffffffffcccc00ff00ffaaaaeeee0000cccccccc0000
  | 0, 3 => 0x8888cccc00003333fffc0000aaafaaafaaaabbbb33333300bbbbbbbbccccccff
  | 0, 4 => 0xccc0ccc0ffcc0000fffffff0aaaaaaffccccccc0bbbbaaaaffff00330000ffcc
  | 0, 5 => 0xffccffccffffffcc00330033000000ffaabbaabbfffcfffcbbbb000033330000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x34230041c62c4408110a4089044414210841c604041411034
  | 5, 0, 0 => 0x5021d0114d14210e534224c114718c64a5147198114718439151425cc114718c48a514258c1146304553508710e29541901135005081110718c4915342310114f1c610e5
  | 5, 0, 1 => 0x14718c7d451c600e51421cc714719011e57421cc11451cc70353c63044d451c631b51463194d463004ca51cc4040d4719064e5147184694d08c10a514718421421cc1155
  | 5, 0, 2 => 0x1c664e29450878c453c718c11451c688e514258439451c6312584718c114718c01153c21cc114718c12051421cc65421cc00a514710e0d463044d153c719939425cc4045
  | 5, 0, 3 => 0x1463004d45a879c451471a9394f1c6128519010e4d4d14c10351c630445421d09c45987184394f1c640451c6044294d14204459491cc11473040ca508730445451c63245
  | 5, 0, 4 => 0x1c600e294508c04453c718c654610e4ca53c21c4394508764e51c6404394508730051c6310654508c12c534718c01421d010e53c610e4d45199393514718cad4718454e5
  | 5, 0, 5 => 0x718c7ca5
  | 6, 0, 0 => 0x50718c40460261c63045b851c630461463044ca6142247304600718438a53451c610e61c630438a694508730461571c630461561c630461421cc40460051c6044500f1c610e50051cc103514718c12d6
  | 6, 0, 1 => 0x1421cc10e65c718c404616a087304600518439350021cc404514718c11165051c610e61421cc10a600718c115514630439360141c640451421cc9c4634718c10a63c51c630460063101135be61c63046
  | 6, 0, 2 => 0x3c51c610e650518c113600718c11150021cc10a51471843a8616f1c610e63451c6044614719010e600f1c630450051c6319500718c00a51561c610e600508710e50063044ca550718c10a6bc718c4046
  | 6, 0, 3 => 0x14718c11e634718c40460051c6300514718c04463c718c10e61c6304291614718c64e61421cc1036146310113600719010e514718438a614718c12c650508730461c631010e6bc718c10a600d1423045
  | 6, 0, 4 => 0x51c664e5
  | 7, 0, 0 => 0x518c11355051c6304600718c10a53451c630460051c610e514718c10e600718c404514718c10a616f1c6304614718c40460050873045
  | 8, 0, 0 => 0x51c63045
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf093f01598971d57fff90502bf096cc03240141f9b7fd7eac990502bf0dfdf
  | 0, 1 => 0xfffff15ea9b3603fffffc55559327f0ab27f15e00037d7ff3690002a6cdf5f
  | 0, 2 => 0xfbb7f155e9b7e03d5366fafffff27f00f6c0feaafc25f7000003a8559320a0
  | 0, 3 => 0x3200fa00003603ffff90502bf296ec57e1bd9ea9b360295fe6f67d59327f5
  | 0, 4 => 0xa8024ea1f76c8283fffffffabf097ddab264fe0aff25b33fff90528000df5a
  | 0, 5 => 0xfbb7fff5ffffffe811200028000075557e92d9bfffffffd5fe00402a6c0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf203f6019a071c03fff02007ff096cc00fc01fffe07fc03fc0ff807ff1ffff
  | 0, 1 => 0xfffc081e01f8003ffffff807f81fff0ff00081e0007effffc00200007e00ff
  | 0, 2 => 0xff03fe01e5ffec3c03ffdfffffffff00dfc09ffffc7fff0000fdf87f800400
  | 0, 3 => 0xff03ffe00000003ffc002007ffe96ffffe12d9e01f80003fff4b67ff81ffff
  | 0, 4 => 0xff03fe01fe001003fffff807ff096ffff03fe01fffa5b33fff02078001fbf0
  | 0, 5 => 0xff03ffe1ffffffc003f0007800000fffffd2d9ffe07ffc3fff0200007e0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 48 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 48 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 48 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 48 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 14
  | 5 => 184
  | 6 => 217
  | 7 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xffcd12d5fceb3b43e86596e1df8bd493dbffbf71cde2caaeb52149fe6fe6496267f154da6186a09c357704c0114e335d0a43b67607197abb
  | 5, 0 => 0x61aa2ae7607e37745f09bcfb5db1d5da589f08bd57eef64457863e7054c8fe7453f9558e526079ad4e3846844dd376be4d7085b74d094dc84b749b33459164af458fa9d6439e702d433bcd1542ec4d2341f0a53841849b8f3d97c6873cf96d553bbad83b3a57398336872eec361023343333773132fc675630a6540f3093e28f2fdcee3c2c6baf662b0e128c2ad2d38528febe8f280f2834262fb06e260ef2d22550066223b6ef7123733974207a04341f16380d1d85073f1d7d61551d72372f1cd3cce41a5310e31321bbed124b3dd4106fdf90104cc5ac0f66138d0e2c51fa0dfedd010c5cc5100a43b67609063c670871e9ba08669b7e07b2cc4607b26202
  | 5, 1 => 0xb7badeb0b7a3286bb73b0e7eb41bdfa3b28308ebb19c714bb12a26c0af29fa3eae8e567cac39b21fac089bbcabcf6c3ca97e6f2da86e819ea6b530a5a5c63bfca42376b1a1cbf27aa0a3477b9ff28ba39f502fb59ee5935b9c3e8d049bc8334f99a5f2cc9960b13698b3bfd59754cfaf972db404967c79a99414ec0892b4184b91d6881f91cb8d368f9a5f5b8c33a7a08a5ce42d87f6375c8651d5e6853f7c0282edf79c81f0c90581b3d79c80be03b27dae4e12787139a07757ed33770a3c5875c5ecac75b9598a75611ce6754e4cd674afe28b706ec0c76fa00ddc6f4ea54c6db928d66d0c3a236cdc628b684073cb66feb18365b0c45f652bb4b7623f7186
  | 5, 2 => 0xfffa82abffd73bafffd187defead6d16fe31e2dcfc881907fac06f96f8dd5c40f8a6eeddf7b168cdf6f65b19f6ed9de4f5f76117f5ad2881f5573c97f4fe7bc0f403a364f14c2e50eea2ab9aee0c4aa9ede85006ed53d943ea902df2e7580b59e6b4e6e8e6992cd1e39ffda2df7dff02de92bb53de2deb8ddb2051afd8b7cce8d7dbf932d6a43cb4d4268c8ad3e09163d3182792d14fb618d14dda90d023c2a5cd601754cc8d0ab1caef5cd6c9f9e649c6b95945c58b3e09c540f07cc5316579c4e84fcac4e295d2c0377251bcc62435bb841261bb2d4854ba1b872db91ef709
  | 6, 0 => 0x522a38b65193853b4e9ea6914e94281c4d9ba0ef4c8433894c6898454bb75dea4975830c492843f747bdfd5c428d03544237b62b3d8c46823c94afaa393824c0377f2b0437730f0532d3405c32a171893134c16c308596732ecf4ee82eb518e42d2c60c42cde55712c56ab272c4f21532c0bd98a2b00d0ed2610100d25bdec562515df9724daf21d21f7589221c6893b1f2790551f16380d1e50a10f1e3bac671e2ba0b81e2551cb1b578f6c1b2ce8521949af15151f25271495c9761419b80513f52d3d12d2d51112b3f5a8116b79040d764c590ae759fb0a03e2b509c6edc50963a5f5079b5dee042f0bce03732ac502280c6e019d2ee6015c1e97001d64ce
  | 6, 1 => 0x9d7cd1db9d4bf3ff9befcb2998121cf397d8addb966897d69546424993cd9f948f5b40ab8ce78f538b1425c9894af979887f5fa98508766b84e938ce84245e13839f2b3c82dce694825980d981788a9180f7dc487f5dffb97d809bfb7d2e058d7d1bd78a7cc1fbe47cab4ef27c6dced079093126776eabe0770f4e3f764585d575294717736c0bfb7308fdf971e0cf4a712a8d6570682c956f89a1c16b17bd386af4db156add4a646ad94e756782717165d90366656abff26519ecaa63f4caac62f7203662c36fa260f1b9816011f9b35d9269495b4f406c5a1b28fc5945dbf358e6f25c58c2679458af97845809953c579c512c5606e48855e50f0853b9c923
  | 6, 2 => 0xe20eb7c4e05b7550e00db7c6de666465de17f42addf615beda9a6646d96ae784d8d3f1efd7d6baf5d4201d1ed33acc35d30707b7d1b0f7d0ceef2316ce52c4facde6bb51cd39c9f0cb3a316acaea9644ca3a6bcec9ea7394c9b67325c31e2fd1c2e94eaec18f363bc13b0927bfe4b3a3bce62531bc35b019b9e3b15eb8cdcf28b799c159b6ae09a1b61170a5b53566ecb331484eb32f8d75b2b1ba1eb1dd415cb066581eb063d173b0375f2aade2fa2faa9dcc29a9e72701a9d456f1a99b710ca935eca6a84eabcda8499a78a6d50d89a6d4f8cfa6b530a5a6850095a4a97db2a25fa3a0a252f922a0d53b08a096d74e9fd341cf9f9ebb499ee863539e13164a
  | 6, 3 => 0xfcd0e089fc4bc64afaa0890df9818a2df96e59e5f7c77553f7af5776f72948c0f609668af414f67ff3c9e944f14c2e50f1063df3efd72888eea19148ee9983a6ee060605ed2257f0ec678715eba9b53beba23326eb523aece781e6fce73aa1c6e5514195
  | 7, 0 => 0xed53d943e269044ad5d7a2ceceef2316c3e14ac6b98e8086b762f0afa78f08149dcd98c6974979bd8fd54a877dae4e12599be9b2569c8b90564c935634b0cb8f2c35619121a8620b202fbf561f16380d14e17f6b0d59fc0a09e2bbbd090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x44062030032402201003040a201000440e203000080a201000000000300214c02010034081201000000a10300048852010000000001000080e201000000000000310062030030002201000000610000324c020100214c92010000002101003100620000410c9203002140e201003000a2010034402201000400e201003100a20000048c420000314c4200000000000200000c4100003108420385400c9301
  | 1 => 0xc91010000085101003040e20100244c0201002040e201001400e20300304022010034085201002040220100344852010040485201000008410300204c0201000000a100000280e20300048c4203000000e10100314c42030040085201000180a2030034085203000180e20300400c9201003240e20100214c12010021402201000280e201003100a20300048c0201003440620300304c0201000000e100
  | 2 => 0x85103000000a101000000e10300000c110100000c910300000c5103000008110100000c4103000000610300000c0101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3000a0020300000020008080
  | 5, 0 => 0x386cd193008b9606541022a50992224078e040868c16281090608407
  | 5, 1 => 0x105948804a072736653250690803060d18b2045121407cf020474d09
  | 5, 2 => 0x626108d5ec0a085e397192a4c3ad4c552a412b05095645020526012a
  | 5, 3 => 0x42097a540d88b520a51831c55a214ccc6831c1d91506256081464414
  | 5, 4 => 0x32edd054c95c911ca4a8208210962ee08223e28137127011b0665882
  | 5, 5 => 0x140868252f4c087859002280979a52341082a55282
  | 6, 0 => 0x2ebdf17045579007121c1824c9c2804d7907d04ac07f01f8d7c4c103
  | 6, 1 => 0x9055faf1a0d79521206908d0238383010425ef9f0d1abc1c78c34145
  | 6, 2 => 0x1b1cbc093009837c80b9534560205e5c6c981220428ebe14335061c6
  | 6, 3 => 0x8e6a0135efc68d2f049951b220438f217c21a346937d020c07f1e413
  | 6, 4 => 0x26be12f060c9c6891411726be1202a3603e844e13e5e34d3f1a4d7c7
  | 6, 5 => 0x72201a2635f46904ca937d0a413810609a83057932abd793264e0c8
  | 6, 6 => 0x1706f8bc08521f032b0c693051e38291024478f0a045
  | 7, 0 => 0x2a689933454a9a2668a953468d152a54a952a54a9a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 2 => checkCutEntry dom_14 roots_14 4 s ws hint
  | 3 => checkCutEntry dom_27 roots_27 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 81 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 81 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 65 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 65 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 11 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 0 = true)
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

namespace S_47
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (5, 1), (9, 1), (6, 2), (34, 2), (7, 3), (35, 3), (6, 14), (7, 15), (8, 10), (9, 11), (42, 10), (12, 14), (13, 15), (46, 14), (34, 32), (36, 32), (40, 32), (35, 33), (37, 33), (41, 33), (35, 43), (39, 47), (41, 43), (42, 43), (45, 47), (46, 47)]
def r1sG : List Nat := [4, 8, 5, 9, 6, 34, 7, 35, 6, 7, 8, 9, 42, 12, 13, 46, 34, 36, 40, 35, 37, 41, 35, 39, 41, 42, 45, 46]
def r2sG : List Nat := [0, 0, 1, 1, 2, 2, 3, 3, 14, 15, 10, 11, 10, 14, 15, 14, 32, 32, 32, 33, 33, 33, 43, 47, 43, 43, 47, 47]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 1
  | 4 => 17
  | 5 => 168
  | 6 => 112
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6c1d84ce
  | 4, 0 => 0xfc8eb9cff959f1a7f743abf9dd0f0393d1979739c82fefd5b775cd69ab46e65ea336aa009da7b43c9b716f699aacf8da9582e4d943388dc539d8bc580c0c570f095da4d3
  | 5, 0 => 0x62a9565a60a9c9b05e21a0ff5c988bbb5a894f8958771c2f586b5fe75733be8e552f9ff24da2ae7e4caec9284bf578e0492b551948dd25c247c3799b472a5778428915fe3eeb80f53e2c55fa3bcb1fd33a849cac36ae48523451ec433310b34930cfd21d30350a9d2c97759429ad6990292d9d8f28674c2e2838446925fc3eeb256c550523b08f0e226216a021cebffc2049202f1c8009fc1c3865231bce423c1b5333741b1f0c2e1ae8b32817e430ae17cc1cdd149a1db61482f4ff140c24991298de201275f20910e55ff60f3c15a00efb49170e9933010e2f101a0e10540d0c62ee2e0adbfd540a3e437e08fee58c08e0bcb704048be2032c121900eb81d4
  | 5, 1 => 0xb2b85cc1b2642fd2b076c7b5af8f23e9acf24c17ac104aedaa84552baa08d4c2a9d2c0eaa9a53a90a94f847aa6ae2af2a68b76e5a130f8e9a10a46229f461f919890094797dd9008952f787694f2743e91c772c091a87e648ef9cc288e29ddb78d8f16378b2b93368a2e856689f1812e89b284528960789f8658c14a822ae1247d71f8a17a4f239879aaad7778ea434677f31de176db1d4076b18e8f76ac8191769b120c76397b3875d782a174c677ee7344437f728d54bd711a0e44700d01db6fef987c6e3f6b906e059f626c74b0656ae0a6816a8be7206a67e36b69aa53186985b771693beb1e6935906968bf73a2688b6ab8668625d5650dd30e6437be47
  | 5, 2 => 0xfdfd51e6fcc33ed5f711396bf048a2e4eb440563e7b08ef1e7889100e787f06ade711439dd2a9112d8d053bcd864bf41d24ea1f9d1f7baa8cfe76057cfe1f5d6ce7419decd2cd219cc6a28b0cbb2c26fcba47c9ecaac6d6bc9b71445c5ea423bc4588886c44f90aec39af751c2fa7688c2c07ae9c2482e35c040662cbf74e3adbd781f3cbca2d123baf40b4bb9af7d0fb99cb93cb87a4d1ab8205f5bb5fbc52f
  | 6, 0 => 0x8e7b60388e29ddb78bed52b3897d8e1687659d588687a92985925003836770ce809264e5802d94657dd7502b7cf4cfdc7c8fff5c7c1ba1ea7b34c34d7b0c15be7ad601e679d23b7c79284dd67620d9db7436c2fc71dd00996e3f6b906b891bb46b6a5fa76b4aab855f849182546b4505518dec914f45f8dd4da2ae7e49ebb803496a51f545dc8d8145812a0a3aad941436dbc100362a5f56348c761633ec86d531a37a6a30d6ffe22ece6e812e699e012d6c228f2c4a52472a8e380129ce8d8629035a3d28fe883826ed43f426cd203e2222272121de4b081e8492181db20a241d9a71c61a02205019fcdcbd19e066be179fa9b7140214ae1255020705552d3f
  | 6, 1 => 0xfe6451bcfa629f43fa30de8bf71d06d6f6ff7fe7f5a92930f43b1f08f365579cf2898410f1ebed43efb05c7bec224d2aec10465bebe312b8e8457dafe6fff9e6e645f105e36264dde1e8a0f2e14790c3df139509deaec489dd60eb97dba82c2bdacc043bda8bdfaeda270f2ed1eec2d0d05e30bdcfe76057cef53eedce7419decb17515ecaa52767c6197f3cc35d1ae4c00361f4bfbf85dbb5d131f2ab087c5a9d0893a99bafae679b553c2b9a1f1c549812195e94d83cf5934b6f31907824a9
  | 7, 0 => 0xe9475e4dddfd62dfd975ad84d37ae575a7be4e76a2db35a47f7c32bb7f3856a27bde9db2578aea253f42ac8c3c6da0a33c08d0232db83c57
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0000000000cccc0000cc00fff00000fff0ffcc00000000cc000000cc00aaaa0000aaaa33330000ffff000f0000000f
  | 0, 1 => 0xaa000000ff0000000000ffffff000000cc00ff000000ff00f0f00000f0f0aaaa0000ffffcccc0000000033ff000033ff
  | 0, 2 => 0xcccc0000333333cc000033cccc330000cc33fffc00000000ffff00000000ff00000000fffffc0000fff0cccc0000cccc
  | 0, 3 => 0xffff0000cccc00ff000000ffbbbb0000bbbb333300003333aaaa0000eeeefffc0000fffcffcc0000ffcc88880000cccc
  | 0, 4 => 0x3333000033fffcf00000fcf0fcfc0000fcf0f3f00000f3f0bbff0000bbfff0f00000fff000000000ccccfcfc0000f0f0
  | 0, 5 => 0xaaff00000000ffff0000003388cc000088ccccc00000ccc0aaff0000aaffbbbb0000aaaaffff00003333ffff0000ff00
  | 0, 6 => 0xff330000ff33330000003300030f0000030fccff0000ccffaaee0000aaeebbaa0000bbaa000000003333aaaa0000ffaa
  | 0, 7 => 0xaaaa0000bbbb00cc000000cc333300003300ffff00003300aaaf0000aaaffff00000f0f0030300000f0faabb0000aabb
  | 0, 8 => 0xbbbb0000000000000000ffccbb000000bb00aaff0000aaaa333300000000ffff0000fff0fff000000000fff00000fcf0
  | 0, 9 => 0xffff000000ff00ff00000000aaaa0000aaffcccc0000ccff003300000033ffcc0000ff00cccc0000ccc0ffff0000cc00
  | 0, 10 => 0xffff0000ffccffcc0000cccc00000000ff00ccff00000000000f00000f0f0000000000ff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x6080804
  | 4, 0, 0 => 0x305970480098b04590610040402800a0c1014004c59504800a0506090013220c1200242c802400444830480048304010005203c72000a344824003058614800289042100050e1812000a101824
  | 4, 0, 1 => 0x261480f4
  | 5, 0, 0 => 0xa3080242a4c283047145890470f2930a641825182c11c42a44610120950101208f29f162411e5184048200a4c290042149851874e28c1640d8e5266828304a4cc8b0421460b206072800a241824
  | 5, 0, 1 => 0x501439004a305903a39548c162412a80e2c11c5182c80f1ca4c60b049d499118401293404011e5263130238a3068b1209498c4a18129318908025263059046a4c622200942901208f2930a303025
  | 5, 0, 2 => 0xa3080202a305820271570c1640128c16404ab526305905aa146101439428c12b0128c1628e0e5522c11c3ca4c2905679498b5670f293182d51c516241823ca5028c2009498b2074f28c4c241825
  | 5, 0, 3 => 0x261411c3ca4c2b72009428c047072a8182c80a5263011c00a4db8b04d9498c4808e28c160c101526308026aaa460b200945b41208f293164199e5263059064a3058904c5460b20c07293164179e5
  | 5, 0, 4 => 0x783059004a305890471460b0c087293200c1005263059036a4cca60609498c20ec028c1624136526e860238a3080904e54c8b060872931674e1e5263059070a4c28d2009498c1640c28c1674e0e5
  | 5, 0, 5 => 0x26988023ca1420c2009548c160a1a8c4c4010e5182c8093aa4c61004e5420c1608e2c282308025270061004a4c60b20fd5407161812930a4013e526305827aa4c5860479459004790a85200c10e5
  | 5, 0, 6 => 0x261461014aa460b2075459014787293182c51c5521461004a3038b0c09420c160c12a9182c11c5261461056a4c60b2115459056787293182d59c526305b238a4c5908879498c4a401293182c80f5
  | 5, 0, 7 => 0x18888021ca1460904715e0c1608e29f0a304825262da027ca31009047149851924128c16d04825903058904a4c60b20c1498c16419a930a24182526305c738a4c2b7047145900404f28c16401465
  | 5, 0, 8 => 0x188048304a14809060949ca160c1293182c84d526305cc04a30586120942900478728c16241085322c48304a2c11c3c39499a18b01293188011c5262c18296a305893a714610040072ca16241825
  | 5, 0, 9 => 0x16404ab3ca4c5905a79420b2008f2a9182ce9c5521460238a4c6200609498c161812930a3083b5182c80242a313101209678b200a7293182e29c526e88023ca14609060949851840ea99082c1825
  | 5, 0, 10 => 0x182c81b42a2e9100479498b2028f2a9164011e52630802a2a1c5900541460b20ac728c16405215
  | 6, 0, 0 => 0x844c28c20098013743080259430590120989b7182c11c6004c2900479498b2008f0e6004c5823879498b684011e60014610043940131840100500305823839498c1640131626146101209898c162411c6182c8021c85898518416026
  | 6, 0, 1 => 0x4c60b20ad460b2008f0e6261c5900479898c16401366321060b20098004182c8025272860b20099493182c11c6182c8090471898c164015363e3059012098c8c16404826504c28c2009898c162418262630590052d9413182c11c6
  | 6, 0, 2 => 0x904c60b2009899a0a308026004c6202009498b202411e62630590048580051840482500305890471400c40404825007c60b1209498c1608e436275060b20098013182c80a552305900471a793182c802600a460b2009460b20241826
  | 6, 0, 3 => 0x266459006098029182c11c5504c5900479898c1640e9c650305900439800c16241825004c60b20754985184011c63e4c28c2009898532308026504c60b0c098f93182c11c6266460b0471800b2008f0e5263058238d9898c16d08026
  | 6, 0, 4 => 0x4cc8b0609498b2008f4e6004c60b3a714985184010e6004c28c0471498c1608e0e626305905679940c0e2c8026262c8023cf989851840182626146100401860b202411e6263058304718999182c182626305900c09898c16401086
  | 6, 0, 5 => 0x26dc60b2009898c0e2c11c6262c802387980280e2c80253e4c59004798999164011e6182c8023839940c16404826004c62620094f8c164010e63230590043980130a401825002c80904794013182c3025182c8021d4d800c16401215
  | 6, 0, 6 => 0x305900405498c164013e6262c8030479aa93182c802626313100609860b200c10e6261608c20099493182c8026003059014396793164011e626305900541898c1a2c8026004c59056794985184011e6263058238798985181c8026
  | 7, 0, 0 => 0x504c60b20098013164011e500305900439498c1640482626305900479898c0e2c8026004c28c2009498c164010e6004c60b0471498c16401826263059004718f93182c8026266460b2009800c16404825
  | 8, 0, 0 => 0x13182c8025
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 32
  | 4 => 39
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf249000ac990a0fb6ff5ffed90a0a0090005f84acc5366f5f04900a0
  | 0, 1 => 0x5206c0a0006f5ff249000f24fc0ac92e3555f86fdfac990a05ff6fff
  | 0, 2 => 0xac9fcaf5ed6ffaa129005fff90a0fff90a0f249355fffffffac993f0
  | 0, 3 => 0xfff93f00db03f55fe6ecf5366c0f5f84bdcffffffffedfffa0c803d0
  | 0, 4 => 0x5366f5fe92f355edbf3f5db6ef5f5ff6fffc92ef5f0000350edbf3f5
  | 0, 5 => 0x5fb00a0fff90a50c903f0a8093505fb4bfd5fe4accffffcafffffcaa
  | 0, 6 => 0xf36fc0f5246c0a16d0caaadb93f55f94bfc5fc6ece0006c0f5f86ece
  | 0, 7 => 0x5f86ecf0c903f05366c0affffcaa5f94aecfb6f3551240c0a5fa4acd
  | 0, 8 => 0x5fe00800006f5a5246c0a5fb4aec5360000ffffffffb69000fb6f355
  | 0, 9 => 0xfff93f50db00a05f84bddac993f50120005fedfcaaac993f0fff90a0
  | 0, 10 => 0xffffffafed93f00006c0aadb90a00490caa0000355
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc00000fc0ff00fc0ff00fc00000fc0ff00ff84acc03fffff03f00ff
  | 0, 1 => 0xfc0ff00000fffffc0ff00fc0ff00c80e300ff8fffffc0000003f00ff
  | 0, 2 => 0xfc0000f00000f0fffff0ffc00000fff0000fc000fffc0ff00fc0fff0
  | 0, 3 => 0xffffff003f00fffff4acf03f000fff8fffcfc0fff0fc0fff0fc0fff0
  | 0, 4 => 0x3f00fffc0ff00fc0ff00c80e300fff4affc80ff00000fff0fc0e300
  | 0, 5 => 0xfff0000fff000ffc04af0fc0ff00fff4afffff4accfff000ffffff00
  | 0, 6 => 0xfffff0f000000003f00fffffffffff84afcff84acc000000fff8ffcc
  | 0, 7 => 0xff84acf00000f003f0000fff0000fff4afffc0e30003f1cfffff4acf
  | 0, 8 => 0xfff0000000fff0fc04a00fff4acc03f0000fffff00fc00000fc0ff00
  | 0, 9 => 0xfff00ff03f0000ff84afffc0ffff03f000ffc0ff00fc0ff00fffff00
  | 0, 10 => 0xffffff0fc0fff0000ff00fff000003f1cff00000ff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 86 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 86 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 86 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 86 then wireAt i else 0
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
  | 5 => 281
  | 6 => 239
  | 7 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfd53f183dc87eb1bcb23f7c0ac3f35379eb49d00940a921272a84142537c84d44aad39f525e7a2490f4c3a260f310d0e099940d100eb81d4
  | 5, 0 => 0x3877e17c375f408a3744137236dcd79e362a5f5635c191a035a2d593359f87d433d41b4433b7fa91308e65df3082df733067b25b2db83c572ce54a6a2cca1d522c8ca88c2bfb2a182bdffd002ba70ff12afcb5a429c65501293f17c528bc15492862d8a2285d950f2847ab8a284267f7282fbf58274ad45e268742f6257757ed24e5917422ef33bd228a92a521945113205ddc191f95e7c21e8a96d01b5f56161ab6ad971a79a95f1a02e17519f21c85195bcfec18fcc35f17db246a17468ce116f3d7c016cf8eec166a8fff1485a1d31318d4f812f3181e11c6c89d0f8615460ca9dcf609ec151906a1e73506160c13049af17f03d8652f01a9deec0062d542
  | 5, 1 => 0x79afeae178b29a8b7810b93177bae78974b2041f74a06aec744e8909744376e473df976571dfad6d70b0f4006ef93c6a6e4570486b891bb469c646fe69895d1b660447ac644396d663c8a4196351d3b3629e79506224127061de8d3a5e81c4ba5c0366d05be839b85a9777b05a1d4a6f5983f2985960b3be586253a357b80b3154ff472e54c4b71d546b450551694d6650c01f154fba224d4e00f6864d7969e04c88c3a94b326cf249dbd4d749b826cb499cf9b3496a51f5472584fb4706c8ee46cc12e34667f3c6465417d6446fea9043ab823e4360c3c2408a4be73f47a03f3e19d96d3cd410cc3c3531193c16750c3c1576853b576e793ae96be338c8c1a4
  | 5, 2 => 0xbc6bd1a3b999cc26b84216c2b6686d82b5bec95eb4caa61db1ef0574ad8b2c17ad675019abfa9a04ab83c99eab8006afaa660de2aa108325a93b3f04a820b711a6b3baa5a5047a27a4846312a4832208a33382009fc4ecea9f74fbc59e466e829c8a96099c6f68f19c2757e19c2738bc9bb53fb49b9fcb3b9a96a6a99a1fd64399d71d2298ac8fca954fc74a94e8617b94cd346392d3d27991cec5189184aa6a8e8150868d1f09698bb319d68aab52088a7c5a3c8a612d248a3bd7e08a2428ec884ac78a87890628876dd910860881c485f3f76c85925003843d4245803db8eb80228bd37f7c32bb7f7ab9b77ca023e27c986e8c7c84f6ca7bde9db279cea6ee
  | 5, 3 => 0xeb1fe0b8e92cbc8de9118f75e8bd0804e8055da2e7d5b861e7d2e7b2e6ae896de43a963ce43552a9e330404de1974ddfe10d21dae0b53806e04f7b22e0344e0adf431c86debee90fdea3bbf7de4818a9de2ceb91ddfd62dfdcd4d230dcd4c551dcb9a518da00bb03d9f27a26d9b54f97d97809b0d975ad84d95cdc98d918ac29d8d4a0b3d5db7fd0d2cfb92dd298fb9ad20d35bbd1eec2d0ceeeaa82cebec40cce6fa0b2ce641a46ce57327fce48ed2ece4803d2cc6c4967cc534804cb6b1e10c994d2b2c89cc7a8c71cc743c6646150c6197f3cc4bbf875c46e0399c2c6cc47c19da270c0d06e90bfe9a7acbe1a1eb4bdfb62a7bd1f9dc5bce3fa0abca814b6
  | 5, 4 => 0xffdba510fed4d303fe6451bcfe461d0efdbe9068fa20fb5ff9be67b3f95958b3f936db0df88f178bf876d9f1f8446897f645f892f59e8997f5994604f336fe24f2898410f138f229ef8d1bfdef720473ed9b5d20ec5a9d0dec10465bebef3afbeb8ec6e2
  | 6, 0 => 0x40f974af3f42ac8c3d6e2c573c18f4a93bfdc7913b576e793b28c1d23adc66a737397a4e36b08dcd3654b14c3645a90035ad773a3327536c30db2671302f8ce23029c4c72f3d66202d532f8b2ca0dbd52ac37c4c2ac1145c29115bab28b930c127ff330126e19bf9265a0f53260be875242661d823f7e92422bc7a4a21c360111facb8561f7033c91ec7ac1f1bd883b61bb76bd81adf15d3180a09ea17fa5bd417a5396a1720d1bf14f61bf814abc54612a2c9fe117b9b0a115886ef114bc4d2112d08c50f49110e0f1d1a690e7023560bde243f09e86dfb09c790d6097b22780954a59e075a67fa073f3ae206a6168f0641460f05427a1e053fdb7b0514ee4f
  | 6, 1 => 0x80493f577f3856a27e779eeb7e5789087df55b907dd631057cb1d1a97c986e8c7be4a26a794e7baa7855a13873f775a673b2c29c73774c1c735d5bff71f6c462719924807167d63b6eef96c16dfce96c6d13ab906cee0d7a6ce020e06975341167243b1366e558d1662cdfd165eba27765d0755f63fbf2cf5f507eba5e850c2e5e2afcce5cb65ad25ba028a85b189c025ad4bfe95ac8c95f59826a4e5929e4ca591e5e5e59033146577b06f95580c95555659c3d53e31fd350d3c3544da364de4d8837c64d81105f4c7768a74b8ab2a84ace58f54ab32bdd4a6988754a4e5b5d49b4a8a74970cc8e472615bb46595a234617139e460f770545e89c5643aa6ef0
  | 6, 2 => 0xb9c6c625b999cc26b98a0a69b79f8e82b784616ab751b9acb656a56fb61f06c8b603d9b0b51216cbb37fd439b317d927b2fcac0fb13bedf6b120c0deafeef332af174ebcaf0b5832ae962dd4ae223ad8ad142de7ac515e29ab4660b2aa0e7879a8b7734da835d8cba82e3c32a8076183a7be4e76a7a8cba9a58c2fe5a426fadaa3ae2370a3a686d7a37fac28a145a79a9db35b619bc5e50598c5d9dc984c2d2e9687c8b8953c0382915af28d90824f638f21860d8ebfa1028e26b2e38de871798ddceb0d8dc1bdf58d990ef48d7de1dc8bf6bb2a8a97401f8a3f56048a37eba78a2872cb8a2530878a2428ec870a39e184db3f77835ab7bd823f9d0e80538a1c
  | 6, 3 => 0xfe51074cfd31b98dfb6b3818faa79ad1f7f0b243f7e915aaf7c23afbf7a8169ff78ce987ec5e1b31ec42ee19eb7fc965eaf55d81ea4fba2ae7d665d6e7bb38bee7827e65e4de95fbe1db9dc7e1ccd6d3e1c070afde7a7a7adbed0874db51547dd9f27a26d8bda17ad49618efd2ad1fe8d08351f3cfd813ffcf73437fcf0cd2a7cde1c7e9cd910a7dcd6708c2cb7fb9faca851d4cc947a993c7228b2ac576b900c4e3c794c3322594c1d923f7c122afb3c066cd23bdcaf761bdb7c2e4
  | 7, 0 => 0xec19ac9ce2354b11db303c9fd0d157b6cec1e1d5cb56f506bcaa8a54983672418151f4be6bca2ef067219c7049b826cb499cf9b33b576e792c66de4116f3d7c014f99a1c14de6d040bf0396e058fe465058847cc05616d1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80e201000000a101003240a201003000a20100204c02010034406202003240e2010040085201002140a201000180a202002140e2010004406202003440220100400c92010004885201003440a201000280e20200048c020100324c8201003200a201000000000100414c820100144c0201003100620200340812010000006103002400e201000000000085400c9301853008030100000000030031084202
  | 1 => 0x2140220100048c42020000002101000440a201000000a10200324c820200324c020100214812010020402201003440a202003100a20200410c9202001400e2020021484202000000e1010030080201002000a2010014480201002000e201000280e2010021480201000000000200214c9201002048020100214c020100244c0201003000220100304c02010034485201000440e202000080a201000440a202
  | 2 => 0xc8102000008510200000c910100000c510200000801010000085101000000e102000000610200000c0101000008110100000c110100000c410200314c4202003040a201003040e20100404852010020002201001440a202002040a2010000084102002040e201003408520200324022010024402201000180e20200404c820100214c8201003200220100214c120100340852010030402201000400e201
  | 3 => 0xc910200000c8101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x102041828404082030408080
  | 5, 0 => 0x3a70d9a3260b841e58a8026509841648890162c38f1c3460b1424407
  | 5, 1 => 0x4a2850408252230888e172e710a10854a930e80984227c89f1a10f04
  | 5, 2 => 0x12258aa60bd2275cb528b16784a40899607562552900a02044e2c226
  | 5, 3 => 0x488878b74e5c0b082dbb54e249b108d9ab412c19b2264c90428b89ac
  | 5, 4 => 0x5501430601df2a084922058b1fbd62244be44f5e274e550257694f89
  | 5, 5 => 0x7e7a42e3cf4b2b8e7090d8d0024550b8244090d842264e0ab7afce12
  | 5, 6 => 0x162e6844f302094afd5bf9681a8b94382297ac93c9549540948586bb
  | 5, 7 => 0x26b97214088a84227e70b34a95ab1670e1224b2020803950450b1430
  | 5, 8 => 0x54a61291743442151699850227c531563454f2e79d8b
  | 6, 0 => 0x62c6a587af6accacaad1eb211e84096261eb0c4f3daf5ebd5ac118d5
  | 6, 1 => 0x8f45d7ae2dd9e555d8dfbd6eb5d162ee58082ebdb082ed579879edb
  | 6, 2 => 0xaf545da6366b8bb569ebd7aa9ebd7a2ec57ab56b56b4c6d3b7b62c31
  | 6, 3 => 0xaec70547a7b0bbb4c45ddae7821e08ed8bbc162cd90952fdbb62ddd9
  | 6, 4 => 0x6366cd8ae12c840811e84c0ec20bb5698b1555ded976a9e843c785b1
  | 6, 5 => 0x767ae9e3c7aa1e3cc6eb1638305aaf51daa16f6d59a879dbb3cf4584
  | 6, 6 => 0x62ef0d7b15ea0454a9ed7b15ae5e776ab9ec166ddfb576bbda9658d4
  | 6, 7 => 0x152c0b555ea54bb74f1e5530231
  | 7, 0 => 0x150b162d52a542c58b162c58b542c58b542d52a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 4 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 7 s ws hint
  | 3 => checkCutEntry dom_42 roots_42 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 168 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(4, 0), (5, 1), (6, 2), (18, 2), (34, 2), (7, 3), (19, 3), (35, 3), (7, 23), (18, 16), (20, 16), (19, 17), (21, 17), (19, 23), (21, 23), (22, 23), (34, 32), (36, 32), (35, 33), (37, 33), (39, 55), (50, 48), (52, 48), (51, 49), (53, 49), (51, 55), (53, 55), (54, 55)]
def r1sG : List Nat := [4, 5, 6, 18, 34, 7, 19, 35, 7, 18, 20, 19, 21, 19, 21, 22, 34, 36, 35, 37, 39, 50, 52, 51, 53, 51, 53, 54]
def r2sG : List Nat := [0, 1, 2, 2, 2, 3, 3, 3, 23, 16, 16, 17, 17, 23, 23, 23, 32, 32, 33, 33, 55, 48, 48, 49, 49, 55, 55, 55]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [43049111519232]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 5
  | 4 => 29
  | 5 => 93
  | 6 => 26
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x786d768e602ad5653e6261c33b4b9e2f33b949ef
  | 4, 0 => 0xfcc56515f6b4cf62eb20c3d7dcc939b3cdcf69e1c224e6a5bfa38cb6b8113876b7f704d1b62f055fb4822558ae411e6da7e01660a6c1b519a525d471910593b08437822782af713e781ced365f70e03b593d645f3da86c9932ff54c5293770892124a3ab1e08f8e00c3d351305252cae04726f77
  | 5, 0 => 0x98b523da9643bded944cb02591a822219095239a904b9e868f1cbef18f028b4c8e0c0c068df1d86189953895884c4fe3877c16b186b2ffa08436b7c784184e00837d8cfd7fe3eaac7d4e8bf67c315aec7be4219c7b0cbde979ebcb4579d197a075f748a370c17eb06e0939926d1db9bc6d0386176cf886a76cf22bba68111a2b5b4308a258d845e6575fa9eb56438df552a92aa6528ef701522758684c0a345d474baa2a462687ee40ce798c3ffe12903fbdc6a13a99b9af3a86f3e637d5f0f432d7b03e3195a5472cafc9f72c3804e72b9d85e01ecf74571df7111a1cdd36261b036c2a1831440d16a391a0143811360cb0f0eb0c0af405046f0bf603b87a4d
  | 5, 1 => 0xfc74dbbded58a70ced3e7367ea66ceade7878000e25311a7db7df5f2d9c7a2bed8b524c4d7837d1ad44e7f1ad44682d9cc4521adc7af0354bfb70f65bb232ffcba7d977cb757434cb73d0fa7b5751035b3c8302eb2fb3da0b19ce71bad872943a57c9232a46bdf47a0dd3c66a087219f9f0a61a7
  | 6, 0 => 0xfc6186b5fab4a6aef150752eef93752cede69525d51ee616d1cd36f1bf98b147bef1a836a3f876e69661eed3963660d16fce627c6e21827539ccfebc2932dee32659db28236d2b7b2352f7d61249c6e811927a611081c7760ed4e76f0893e0840259a61c003c1023
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x330033003300ff5500ff005500ffa0000000a00000f000f000f000f0cc00cc00cc00c0cc00cc00cc0000aa000000aa00000f000f000f000f
  | 0, 1 => 0xff00ff00cc000088000000880000ff00ff00ff00f0ff00ff00000000cc00cc00cc00ccaf000000af0000ff000000ff000088008800880088
  | 0, 2 => 0xaa00aa00aa00aa000000000000ff55005500550055a000a000a000a0880088008800008c008c008c008cff00ff00ff000033003300330033
  | 0, 3 => 0xaa008800aa0088af00af00af00afff00cc00ff00ccaa00aa00aa0000cc00cc00c000c0cc000000cc00000000ff000000fff0000000f00000
  | 0, 4 => 0x80008000800080ff00ff00f000f0ff00ff00a000a0ff00ff00aa0000ff003300ff0033fc000000fc0000fc00fc00fc00fcaa00ff00aa00ff
  | 0, 5 => 0xfa00fa00fa00fa000000000f000fee00ee00ee00eebb00bb00bb00bbaa00aa00a000a0ff00ff00330033ff00f000ff00f0ff00ff00f00000
  | 0, 6 => 0x3300ff003300ff5000500050005077007700770077440044004400445f005f005f005fff00aa00ff00aa0000cc000000cc55000000550000
  | 0, 7 => 0xaa00a000aa00a0ff00ff00c000c0ee000000ee0000a800a800a800a8c000c000c000c0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4047310218c4085310304c20403
  | 4, 0, 0 => 0x309480424408142440954244094430b280444408144442c6424409344442c5444b0404309112444405043c42ce43442c143042ca42440884
  | 4, 0, 1 => 0x2445c743c42c1424409c44442ce410b081411b69742440d742425c041025d9400408131025c14118097410b0564
  | 5, 0, 0 => 0xa0910b5d6610b697530910b9d4910b5d6598910b55662442d4594910b51642442d7532310b5d4c8842d7532111a5d4c2442e0530910b7d4c2442de531d11a5d512442c85
  | 5, 0, 1 => 0x309114414c10b69552442d7b94c244b4859892d7016610b5d952442c25d4c10b694530910bb1662442eb5989117416a2445d0598910b054ca442c150091025d0c2442ce5
  | 5, 0, 2 => 0x44910b514c2da5c052442db5d4c244050533210b054f2442d753092d5014c10b55953042d7c54c2442f05304697414c24b50053042d4654c10b6815309bcb514c2445505
  | 5, 0, 3 => 0x30910b155110b69753042da394c10b819534910b5d512442d553095d0014c11741953092c1014c10b05953092de014c2442f4590910b054c8c45d0530910bcd4c2611085
  | 5, 0, 4 => 0x3098785d4ca582d753042d7dd4c2442c654492d7015110b5d9501110b051110b5c1530912c414c2442f6544460b5d512445d0544910b054c2d7019530910bd5662442c85
  | 5, 0, 5 => 0x1124409753092c8014c10b219544910b714c2442fc5ec910b5d4c2442105304e8b5d4c2442f953c42da5d6a2442d7594910b5d4c10b6885
  | 6, 0, 0 => 0x30910b5c06309bc42d7600c2442c8530910b5c860112442d7530910b5d0630910be17600c24b5c0500c10b5d9530910b5d9600c2445d0500c2442c1530910b5c163091182d7600c10b69753322442d76
  | 6, 0, 1 => 0xc2442d5530910b5d5630910b697600c2442d4530910b5d460262442d753098442d7631d2442d763292442d7630912d2d76
  | 7, 0, 0 => 0xc2442d75
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x54a552787f87bf5005000d5ad527ab5abfcab5aad878078402a52ad8
  | 0, 1 => 0xfffaad82802840ffffffffff0090ab5abfc7a07a48fe0fe4829429e0
  | 0, 2 => 0x79c79e20000127863861d518512229428c02b52bf8ffffed854a5403
  | 0, 3 => 0x79479e07bd7bfaff5fffc79c78c0ab581b4aa0aa4801f01b7d40d400
  | 0, 4 => 0x100120fffd5b7fff51b2fff78d0feafe4bfe0fe48fffffff79f79f7
  | 0, 5 => 0xfdefde70002a48fbdfbfe7de7de379c51a2fff5493ffaff6ffffd490
  | 0, 6 => 0x55f55b78428405d6bd61f821821cae7aeddffcffea01501b48608608
  | 0, 7 => 0x7987962fff81b4fa0fa4879c79e28108124
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ef1eff06f06ffe10e100e10e100e10e100e10e100f90f9001ef1eff
  | 0, 1 => 0xfffe100e10e100fffff00fff0000e10e1fcff0ff00ff0ff00e10e1e0
  | 0, 2 => 0xf9cf9e200000ff063061de10e100e10e100e10e1fcfffff001ef1e03
  | 0, 3 => 0xf90f9e0fffffffff0fffcf9cf900e10e100e10e10000f00ffe10e100
  | 0, 4 => 0xe10e100fffe100fffe100ffff900fffff03e10e100e10e1fcf9ff9ff
  | 0, 5 => 0xf9cf9e20001efff9cf9fefffffe3f9ce100fff1e03ff0ff00fffe100
  | 0, 6 => 0x1ef1eff00000001ef1e1f000001c1ef1effffcffe200000fc0600600
  | 0, 7 => 0xf90f900fffe100f90f900e10e1e0e10e100
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 61 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 61 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 61 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 61 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 2
  | 4 => 12
  | 5 => 28
  | 6 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xdd832eddb62f055f
  | 4, 0 => 0xed262494d8bd5f1bc5d1fb16b5751035b1b1ba55a4e3a8cca3c1e9d196fdb3173a86f3e6251e961c13fca46b130c2408
  | 5, 0 => 0xf1a37d7fe378e03be1f6ec58e0483b6dce35c959b4e885dba5e2e6eba542467ea52812d993e7046c93ccd0c7936795649256e2798936ea91842ec11f820c535281b750a680fba0677e36a1b872d37f0d7168902f6cdb5fa66486db6d600d4e1d5eeb8f225b331a8b4a29e99d3272ca6b
  | 6, 0 => 0xf7570b67d8f9f269ba2e0454a5e2e6eb82092a6e67d0cec255bbd1f444608fe23ed5279027b801ee165cbfdc0322b61c
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x200800000e1000000c2000000840000400800000000000014200c4028800006008031002200621004008531080000620803104020009188400c53108020062100310c0200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x20
  | 4, 0 => 0xa80941cc529062
  | 5, 0 => 0x8a6116318b82e0f494af625c56b98d614ab
  | 6, 0 => 0x6318c6318c6318c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 29 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 29 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 93 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 93 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 26 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 26 → Z 6 i = true := (range_split z6_0 z6_16)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 8 := S_55.noCircuit

theorem low_59 : Lower dom_59 roots_59 goal_59 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0000, 2, 18)] (by decide +kernel) (by decide +kernel) low_43

theorem low_62 : Lower dom_62 roots_62 goal_62 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5555000055550000, 2, 18)] (by decide +kernel) (by decide +kernel) low_46

namespace S_63
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (5, 1), (9, 1), (6, 2), (18, 2), (34, 2), (7, 3), (19, 3), (35, 3), (6, 14), (7, 15), (7, 23), (8, 10), (9, 11), (26, 10), (42, 10), (12, 14), (13, 15), (30, 14), (46, 14), (18, 16), (20, 16), (24, 16), (19, 17), (21, 17), (25, 17), (19, 23), (19, 27), (21, 23), (22, 23), (25, 27), (26, 27), (29, 31), (30, 31), (34, 32), (36, 32), (40, 32), (35, 33), (37, 33), (41, 33), (35, 43), (39, 47), (39, 55), (41, 43), (42, 43), (45, 47), (46, 47), (50, 48), (52, 48), (56, 48), (51, 49), (53, 49), (57, 49), (51, 55), (51, 59), (53, 55), (54, 55), (57, 59), (58, 59), (61, 63), (62, 63)]
def r1sG : List Nat := [4, 8, 5, 9, 6, 18, 34, 7, 19, 35, 6, 7, 7, 8, 9, 26, 42, 12, 13, 30, 46, 18, 20, 24, 19, 21, 25, 19, 19, 21, 22, 25, 26, 29, 30, 34, 36, 40, 35, 37, 41, 35, 39, 39, 41, 42, 45, 46, 50, 52, 56, 51, 53, 57, 51, 51, 53, 54, 57, 58, 61, 62]
def r2sG : List Nat := [0, 0, 1, 1, 2, 2, 2, 3, 3, 3, 14, 15, 23, 10, 11, 10, 10, 14, 15, 14, 14, 16, 16, 16, 17, 17, 17, 23, 27, 23, 23, 27, 27, 31, 31, 32, 32, 32, 33, 33, 33, 43, 47, 55, 43, 43, 47, 47, 48, 48, 48, 49, 49, 49, 55, 59, 55, 55, 59, 59, 63, 63]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [67333225709568]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 18
  | 6 => 302
  | 7 => 385
  | 8 => 106
  | 9 => 13
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfc844533f87e0faff0a2df9ed5b10f0cc92a1caeb8e7b368b0425b55aecabef28e6698138c86f2a38b4d98527a88971b7593c8b85ca4c32f3d94121123a041322313ec5819d8f389
  | 6, 0 => 0x2f5837352f44bc3a2f19f7a32ecc4cda2dc27f972dab70d42bd36d122af6f7e52aa30f1b2a917e782a2680d12930661b27c99699273543ea2611ef1a260e37cd2603811323d6319c23bc603d22e74f432236288821d43688219821e61fa5f7b51e1608841e15ad701d59dbad1d1b9c1b1d093c711cd4b16b1cc77e8a1ca4ab141b414da31a9dcc681a1cd76318a4b39317a69e281681d5071630d01314c3af7b13cf5a9713c30c1313bcc61c12e55c101279b51d120f368c11f6cece0f99c65e0e79a70c0d85e62f0c9164a50be946530b1fabca08b0608d06ea4ec50542de1504fb835d0432748b02ff1a6001f6d7f301c4b08b01b60b0f0196fffc00517073
  | 6, 1 => 0x616079266111524760d573b560333b5e5d753ee45a4aeae65a1bae1458d9320b56eb500256c8bc26549e58dd5368b8ce53529384532475d052de306d51ebfacc50f454ae50df62b05088ef99504355824fb05e344f7e36cc4d461be34d42f0c64cba53694b7efa684accd0644a5305234a4de9fd49f1bf6949b288a048ba7b1348abebed481d910d47edb25c47c6dc974396c3e04318f8e44013c3753ff170b23f6b30cf3ef5f9263ee107283edef79f3e12c7723dd1c89a3bf5e13b3abbf7e13a739ecb392ed53138e89315383ef5c9380c93553801dc9b37b3962836bc1f8b35ef20c433d2921032ac6529327ae4c032530d613213d69831b4611030362fee
  | 6, 2 => 0x97add7f295a7389d958062d89293557990d27f25905d3dd88de4435a8dcd49b68d3ea8b88d24b7108cd5ebcc8caf7f678c9a8d698bd505418ac8737d89a71dae892ce6f7882d250c871cbb8286946032865858bb85c6199685bb62dc856d1c69833bb76a82a31f2980e49c4b7e128c3c7defb62f7b8a67cc7b51e6c27b36bde67a383b44785c955c784c3d1077e00712772e8b6f75ef01e775831cda7513f0ec74bd72a173cb755b73c7be0e73bd0754730235e66f88b7b86e619e266be68d116bac02296a9992406a5e31556955a11169538b3a69311f1d6929058e68c40839665e39d4662ddd3c6595d04e6560246963f71c2163ea565462adb87e617c9254
  | 6, 3 => 0xd4d641c3d43a094bd41ab047d3de9ba5d125c1b8d05ca56ad05c272fcf6215dacf4fb630cf1b2b2ace9e228ccb5aab05ca98c28ac943ee0dc90b6d03c839097ec70a293ac69889dcc63e45b8c52bd5cfc455b04bc43d488dc276f8e2c2356fc2c1e0401dbfeb20b1bf47170abaf6da4cb930c884b8531881b852f25db78957d4b741fd1cb70d117bb4fd3cf9b4f821d3b352f7ecb34f568fb297ea32b23eed05b1b691b5b1b0a262b17d9391ae8ef9f6ae5de8edadb0c883ab86983daa7c8eada8f87ec4a7d53455a7326cfca6113df7a279ed09a25b9960a1223f0f9ebc5f909eaddaef9e98e8f19c1a15d69a840d8099ba641d99883cb5991b170a980c8b64
  | 6, 4 => 0xfff87346ff896a85ff00cd28fee322fffe09568bfcc1ccb5fb00f4d2fa0c154ef9401e7ef90ef2fbf84becdef6b20505f5b111f3f4ebf33df30184faf2e7ec39f237ea71f033734af006fa02ee5fa06eee19a85eed0271a0eb1ec402ea175907e902994ae773ea5ee741c2f6e6d49d4be6190bcfe5219532e38083e3e263b4ace1607162e0b558c8dff1ea93dd3d71a4db76dfdada61adb1d97bbda9d8a4cfcbd881f9bed7f49722d7e8a131d760a3efd61cab5bd52dc902
  | 7, 0 => 0x2e70df342bc334592a20277c298901d7290c4662288ca76e27893062270591c12611ef1a25c53729256512812507dd4b246a0b8a2399309c2304dae022b7fe0e22a9756721f0559321d7edd5212acd6b2125b16720b537d61f2a40481ec8714f1cbc7c481c7283ac1ba9074c19c4d8d1194a9f681929eff618917f94175cc03e173ca74e16cb6dcc168e4be6161b6076158ad4da14d1b9a31423330212f1c9131279b51d1227f09d1212edd90e82fdc10da2053a0d8247cf0d2f75e70c8c3c3f0c1f09b30c1b94cd0b4d58720b236e970a0eeb570964659509213d85080a2aed07fa3d5d076287e405dba0bf04cd92c703fa65070129179e009978f500149251
  | 7, 1 => 0x55ec56f3554258ff5522f61052ab61e55158431f505da39b4ee29ddf4e3ea2d24dda2f914dd683584d3699634ceb75384cd672744b43dff14b053a144a5305234a4de9fd4a4cd7ba49da573b48f220d548bfb0db47edb25c47e2fba24794b52f46cb38cf446cd0eb441ced8e43b3b11741f8e2d84106038a40fb4cd040ad065d3fed531a3f66d0453efb16aa3e12c7723d51cce33c8ba8af3bec9c393bd827d03b43414d3ad816ec3935d5823851a76a380acf4537e2065137cfb53337b032a8370638d33645a01a3582312934a7d0ef3403b3df33eeb11b33e9102333a2dd74339c7f50327951d1317940ed30e806613039d3cb30362fee2f1c546a2ed10623
  | 7, 2 => 0x7a5931837a129f1079cbc2de798c309f797cba9a796d3e7d78d9e79777012f0a760b20f275300ff7749f653973cb755b735d3d7c72ab5f4f71e21fda715db15b7152b6dd70be61217062fba86f68f40b6dabeb1f6ca5bfe46c85efd36c66891b6c4760526b58ac7e6a2c09ed69cae70767eab27b67d19928677e5f126772bf21672c0964670425a9667b89e265df9c0165b1ef59629c6e7c61d9161e612d715260d573b560ab4f5460a462ac5f1837695eca40875d9b83545d915def5d317bad5c9b72705c4850ef5bcfb5ce5b791fcb5b3bce105a757c235a107d7559f337a659edc4e359d8d2e559d88ff4599310b758af6a5b589b9a1a578a7e9756d3c255
  | 7, 3 => 0xa8d0e661a86c7320a7c8dcf2a74c96f8a5d62380a53388bca52e65f8a49ee96ba468f3e0a3a5dd34a383d1a0a317fe4ba214873fa0a58af59e7f6eff9e5912e49bafd4dd9b9009999a47073599883cb59903f63698bec055986826a997c7f16797680ef19729b94e9660587195e357e795a7389d959c81e3954e3b709487229192a08de39226572c90f1fd328ec5f6a58ead3fb68d7bbbdb8c0605448be51f988ac8737d8a452ef089a6227a8991ae11883db46387439401869dc0c18680830a86489b978597ada685893b74844b56f7841cbaf9841b456682b2a8608261573081a2966480df13398032d8127faa46a77f9934147d4a419d7c2a65757b477b65
  | 7, 4 => 0xcd9de1f5cd63cce8cd4f2080cd36b8c2cc4f8ac5cb76f68ecb71db68ca2b492bca21b0f2c9fb379ac9a339fdc8d4c5a5c861da35c7cc2551c785491fc7183362c70a293ac6d9a3e1c6936dd8c6033fdbc56938b8c4596798c3f04a81c258eb7ac22a38b9c1a1f633c0c020cbc00e3379be1300c5bd71b8c6bbaadf54bba81f8dbb67b744bb657160bb49c479ba3f7614b9a901a3b990ef73b98d4c4eb91232bfb732dc51b5a438bcb58b1f69b57ac8adb52c4562b4800872b36b759ab25b0c10b1d2b0c0b177d426b0b0c1eab0912b08b04fd04aaf8f0adaae8ef9f6ae7a07f8ad6ee3eaabea86aeab86983dab735d3eab556cbaab550995aa92669daa668231
  | 7, 5 => 0xff60f417ff1cec33fe6a482bfdb13b06fd48911bf95b18eaf9552142f9401e7ef9008fb6f8353d61f8200872f72f125df6b5bc52f642186cf4081177f1bbfcddf1ad4a04f125715ef0759b76ef4e4952ef127c04ee5fdd46ed90dda1ed89bb0ced2ee0bfed1e90abecc427b6ec55144bea59e197e9f6ac67e98aa9ffe94cb292e8822df7e8391ceae741c2f6e636e1d9e6352adae621aceae5e95733e419deb2e2c8a1c0e1d5d790e162ce29e112c699dff1ea93df4d7c08dd4fc2c2dcd80bdadbb35c8bdb35421cdad3212dd8ec8c0ad7f0ecd4d74e570ad4eb7512d4574702d43ec294d436cf52d41e742ed36d52f2d36c2b26d2ca2b1fd10eeb0ecdb04a42
  | 7, 6 => 0xffc5cc4b
  | 8, 0 => 0x967edfc8956a5a7b92427637907613238f9730f68c0b847c895dd9a188a3b6dc85b3ccb17a51c30477afb27770e422b06e04382c6952e2d9684ad96a64d6e24c628c80ec60c081b75fb55da95db7a25f5cb7917b5b1760205a0f56b159af2fc256cff38d555e780a52c780f0509f8ca34df64e9c4c8d80f449e5240847b0d43a46e757da46cd9c50449d41de4488eff643cfd02240c925683da141243b6b92a33a842e22386dc675382614fb376a4f693661bf2534f9221f34bca48e31dfadd32d2b64b729ac83962781934224f1d90e22b3913a21f40ce01c1160c619728323141f8fdd10af57190ee1ec2f0c56f73409213d8508165c680801277900851c91
  | 8, 1 => 0xff7d1322f911b28ef8350b36f5fa2ad6f24622c7f1419069ef2e9b0fece046c1eb8687baea982129e4386609e3cc9162e3bfbaacdd44ebefdbcf7b96d41e6794d1c37e0ecdef810bcd52d7cdcb41d630cad7f953c911e78bc88323f1c58557c3bf75efa6be620e8cbb67b744b72db5ffb6c414e4b4800872b35ff266ab7128a0a8fc3611a888922ba77db8c7a768b603a64e8b36a3bd12ada156df129e9b8e0a9a7f96a997e41072
  | 9, 0 => 0xf92dd199f61649e1eab44034d43a869fba47a138b749d50a8f8b65ae77cbd18269742fbe62a89ff73e51fe3b3ba453600efe0b3a
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff0fff0fff0fff0cccccc00cccccc00aaaaaaaaaaaaaaaaffff3333ffff3333ff00ff00ff00ff00f0f0f0f0f0f0f0f0cccccccccccc00008888888888880000
  | 0, 1 => 0xbbbbbbbbbbbbbbbbffff0000ffff0000333c333c333c333cffffffffffff3333ffffff33ffffff33cccccccccccccccc8888888888888888ffffffff00000000
  | 0, 2 => 0xaaaaaaaaaaaa2222333333333333ffff00ff00ff00ff00ffaaaaaa22aaaaaa220f0f0f0f0f0f0f0fffffffff333333333333333333333333ff33ff33ff33ff33
  | 0, 3 => 0xffffffff33223322ffffffff03030303aaa0aaa0aaa0aaa0ffff0303ffff0303ccc0ccc0ccc0ccc000030003000300035555555555555555ccc3ccc3ccc3ccc3
  | 0, 4 => 0x4444444444444444ffff0003ffff0003bbb3bbb3bbb3bbb3aaafaaafaaafaaaf000f000f000f000f5454545454545454ffff0033ffff0033ffff1111ffff1111
  | 0, 5 => 0xffffffff11111111ffccffccffccffccbbbabbbabbbabbbafff3fff3fff3fff33330333033303330fffcfffcfffcfffcffffffff00330033a8a8a8a8a8a8a8a8
  | 0, 6 => 0xfcfcfcfcfcfcfcfc8880888088808880bbb0bbb0bbb0bbb0000000000000ccccffff3322ffff3322ffffffff33303330ff11ff11ff11ff11aaa2aaa2aaa2aaa2
  | 0, 7 => 0x888c888c888c888cffffffff001100115554555455545554ffffffff00030003ababababababababaa88aa88aa88aa885550555055505550aaaeaaaeaaaeaaae
  | 0, 8 => 0xffff3330ffff33305544554455445544aabbaabbaabbaabbaaabaaabaaabaaabcccfcccfcccfcccf000c000c000c000cbb88bb88bb88bb88fb00fb00fb00fb00
  | 0, 9 => 0x4440444044404440ffff0101ffff0101333f333f333f333fffffffffffff0303ff30ff30ff30ff30aaa8aaa8aaa8aaa80303030303030303888f888f888f888f
  | 0, 10 => 0xff0cff0cff0cff0cffff0011ffff0011ffffffff010101018b8b8b8b8b8b8b8bffcc3300ffcc3300bbbfbbbfbbbfbbbff3f3f3f3f3f3f3f3ffffffffffff1111
  | 0, 11 => 0xffbbffbbffbbffbb0101010101010101ff03ff03ff03ff03ffffffffffff00333322332233223322888a888a888a888acc88cc88cc88cc8888bb88bb88bb88bb
  | 0, 12 => 0xffaaffaaffaaffaafafafafafafafafafffff3f3fffff3f311111111111111110033003300330033eeeeeeeeeeeeeeee0055005500550055fbfbfbfbfbfbfbfb
  | 0, 13 => 0xffeeffeeffeeffeeeee0eee0eee0eee0fffafffafffafffaeeeaeeeaeeeaeeea0044004400440044fffffffff3f3f3f3ffffffffff33ff33ffffbbbbffffbbbb
  | 0, 14 => 0x5000500050005ccc8ccc8ccc8ccc8ffffffffbbbbbbbbfffefffefffefffefefefefefefefefefca8fca8fca8fca8f1f1f1f1f1f1f1f1f0f3f0f3f0f3f0f3
  | 0, 15 => 0x11001100110011f4f4f4f4f4f4f4f43377337733773377fcf8fcf8fcf8fcf8ff44ff44ff44ff44f0f5f0f5f0f5f0f5ccddccddccddccdd
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10381980aa10182025d420706042a840608296508080852aa301821451420302149a921c1c8095182c38522a202072025420304047a881c0c28d5182c38a0aa10182022544040e182a8406080805
  | 5, 0, 1 => 0x60304508a8406080995
  | 6, 0, 0 => 0x103818244458421060850962410182146584200e0c505618103831415890e0464895624383833a458604060879163e381820a458404062879363c383831415840e0e4051d610101821475841c04282956103819b0a69840e1e449956
  | 6, 0, 1 => 0x10395033675841c0e0c5056528418214158404060852761810182145d841c06085286243818a1e4d840e049c895610983831415890e060851d61038199228d840e06092916103818a488d8904041489562438189224d84040e0cc916
  | 6, 0, 2 => 0x10103901415990e060829160010182021544040608a11610383b1141584040424895624383833245840e0e0d81165e80182141586040614893610117030425840406148a3610381825a4582030404291610396030aad840e0e405196
  | 6, 0, 3 => 0x243970304258421060853a62438185228d840e0609c916103818a708d840e0e0d391610101b7042589040e0c29162438182149d840e540cdb66103880a0a8d840e0609a916080c10a0ad1843306082916103818a1e4d840404287956
  | 6, 0, 4 => 0x18101821465840e0629fa3610101820c159f0e06085056243810a1e55890e0e4050562410182142584040609411610395033665890e04248956103838314f59e0e060850563c3818214658f0e060853b610385272655840e0e0c5246
  | 6, 0, 5 => 0x10381821511840e070c2c26103810a1e55840e0e40509610381ba224d840e06287a36103a002143d8604041489561038182150584040e0c50f610105052655840e06248a36103818214ed890e06dc1096103a0020a4584040e0c4916
  | 6, 0, 6 => 0x2438383143d890e14149956103819b0b25840e0608548610383903a4584040608e916103810a445584470e0c291624383831245840e0e0c538652381821465840e0608546610381821515841c06085196107018214ed890e06094116
  | 6, 0, 7 => 0x98701821415840e540cd8961038383143d840e06908a363c38182142589040608c916111c182141586040e0c2916103838314fd948e0608545610388020aad860b0608505610383cb0a45840e06dcda86103818294458404063c8936
  | 6, 0, 8 => 0x1038383153d840e0e0c525610383903245840e0e40d856101018214e98f1c0608505611381821415840e0629ca3610101824e45840e0e0c52261810182142586040608b916102c2071415890e063c893610395030b35890e0608e916
  | 6, 0, 9 => 0x10381826045890e06093916108418a0a4d840e20148a3610101d10425948e06085096080c10522d1841c06085096103838314b5840e063c8936101010f225584040e4029165e38182143da8200608505610981821415840e06dcd9d6
  | 6, 0, 10 => 0x24381d1042586040608c916101018a324d840e06dcd99610381821551890e043c895624383900a458904060849161038c912655845306085056103838314d5840e0e0c552610383834845990e0e0c5056243818214e9840e06dcdb66
  | 6, 0, 11 => 0x523818214e9840e043c895610383901245840e06294236103818f228d8404200c109610381d10aad840e80087916103818214f5840e060a0916103818a948d84040e0c791610102912655978e06282936103818214918904060850f6
  | 6, 0, 12 => 0x101010a325584470608291610103831475840e06085386241018a0a4d890e200c1096182c1820a4584560608505624383831e45890e0a449956aa3818214158604060808561038390143d8404060850f6243818a324d840e060a3116
  | 6, 0, 13 => 0x3e38182141584040609d116103818a8c4d840e062a293610381b70b35860406084916103850f265584040628493610381b73625840b081c2916103818214fd840e0e0c791610384912655978e042829562438182143d840eae282a36
  | 6, 0, 14 => 0x103810a4e55978e0e0c50561038182153d840e06085256241010a0a55890e0628493610383835a45840e06293a3610103831465840e060ac8f610381821561890e0428c95624383831475840e0e0d29161080182143d8604060850f6
  | 6, 0, 15 => 0x1010199224d840e0e0dc916101010a1255890e0e0c5196108018a0a4d845306082916181018a0a4d840406282a36103818214b582030428085610383836a45840e062ad236103810a7655990e0e0c291624381827445840e0f5c5056
  | 6, 1, 0 => 0x103838314ed842106085196243818a0a8d948e062829361038383149d89040e0c5056103818214d5840e06087db610cc1821415840e0608552610381824845840e062a42367838383141589040608791664381821415840406085146
  | 6, 1, 1 => 0x108010a0a55840e069c8936181010a0a5589040614893610383dd14158421060854561038383151184040e0c5096b88418214158f0e04282956101018214a1840e0e40791610101821e45890e06648936243810a1255840e04a08956
  | 6, 1, 2 => 0x1010189224d84470e0c5056243838314258f0e0608528610383835045840e540cdca6243818214a1840e0e402ab624381821e45840e06748a36103838394458404046489561038383152184040e0ce916
  | 7, 0, 0 => 0x1038182c4287b881c0c1052385c40e0e0c5240ae207030428d99710381d114164b881c0f0020a45c0081c0c10f22c2072a0e0c51d7103838314248b881d7c1821e45c40eba0c10a0ae20e036e085057103818214a08b881c0c50f0a4dc40e0608505bce0040406148936
  | 7, 0, 1 => 0x10381e614151b8010383833a4584045c0c10522e2071006148937101018214648b881c0c10522adc40e060851d46e2328406085057002070314911b081c0c505c84dc0121c0c29126c207030429d637002108304282b081c0f002143dc40e5c0c11922e2072a0628d857
  | 7, 0, 2 => 0x10101d104282b801010105225580081c0c49126c0178e06085056103960304148b881c1c18a488dc40e062879126e2075104148957103818214748b8010101821465840e06dc11922e202670608505710381d10428cb881c0c10a7615c0081c08c912ac2070706087917
  | 7, 0, 3 => 0x487030428cb121d9c1821415c40e5c0c51926e20707066c2917103818a0a4f0b921cb81820a45c90e060851922e20737042941570020703143c9b081c4010a0b8dc40e06085450ae202036e082917103810a0b24ab881cb88021415c40e04287852ae2072a0e0c5197
  | 7, 0, 4 => 0x24381b704148b881c0c10a3625c0081c28c932ac48703a2085057103810a0b90ab8024381052255840e0608505b6e23404060829171038182149c8b881c401821465c0081c1c19922c4820304282917103950314151b8010383831491840e079810f22e207030428ca37
  | 7, 0, 5 => 0x10383836e2943ea24381820a45c0081c0c29146c0040e060853b6103838314164b881cb8182143dc40e0e0c50f0ae2021006085057d24870304148b8010103830a45840e060852892e2072e06084917103988304282b881c0c10a0b35c012080c10a0ac2070707442917
  | 7, 0, 6 => 0x20703042a2b081c0c10a0badc40e540c10a50e20703042829a7103838304293b80103810a1e5580081c1c80a0ac004040608509610381b704248b881c0e8821425c40e540c10a94e0040e0424895610381e214151b881c0850f2255c40e0e4050522e2020304284917
  | 7, 0, 7 => 0x101038304282b881cb818a124dc40ede0c1590ae48703042849171038383dc282b881c0db821489c40e063c29126e2076d0e0c2917103950706284b921c401821415c40e0e0c29146e2070706282e47004870706148b081c1c1ec1415c40e06dc10a1ee0040e06085466
  | 7, 0, 8 => 0x2070706248b081c0f9021415c40e06282a384e20703e208505710381e0043c8b881cdc10a3255c40e5c0c13a22e2070304284a371038383143c8b881c282912655c40e060b10f22e0090e0608509610383836e28eb8010381825045840e0628293c6e20703e0085057
  | 7, 0, 9 => 0x1038182b2148b881c0e8823245c008400c10a0ac2070304292057003020304282b081ca81821475c40e07cc10522e0040e540cd856002070706287b08ca101820a45c0081c284932acbc70304282e47181018214148b881c401821425c01e1c0c10a0ac207036e28d857
  | 7, 0, 10 => 0x103971004148b881c087852255c404074410522e2072a0e0cd85710101e604282b881c0c10a3325c40e0e0c50556e207030429dc97103ba0706282b881c0dbd11415c008080c11922c2076604148957243838304282b881d7c1821415c404ce0c10522e2070304287a77
  | 7, 0, 11 => 0x103838315d82bf524381821415c40b080c10a0ae2070706282c27243b38304148b881c0e18a0a8dc40e581c18a0ae2072e0629d13700a470304282b00107018214158404060850f0ae0040e063c893610383836e28cb881c0f105224dd78e060b10a0ae0040e0608e916
  | 7, 0, 12 => 0x1039703042a53881cdc10a1255c012080c10522c207030429d117103818ab2149b881c0c11b0a45c40e0e0f30522e48703a208291710381820a46db881c0db8a0a8dc40e200c11922e48703cc085057103838304748b881ca81821465c0121c0c11922c2070304292237
  | 7, 0, 13 => 0x1010182143c8b881c0e8821245c4210608505c6e210ae060850571038182f0282b881d9c182143dc40e5c0c10a50e7870304282c970020703042923081cb81821e45c40e0e0c78522e20210060829170020703049c8b081c1c18a0bddc90e060850f0ae0040e0e0c5396
  | 7, 0, 14 => 0x103950706148b921c401820a45c40e0e0c11922e00404060850f61038383042923881c0db821e45c404060b10a0ae2070304284c97002070214a0ab081c1c1c31415c40e074410a1ee207070628d9d700207021e44ab0010383900a458008080c10922c20702c4148957
  | 7, 0, 15 => 0x103b68304148b881ca81821425c40e060829146e0090e060849161038182d8282b881c1c18a36d9c0081c0c52726c4870304287917108018214172388081c1820a45c41c060850592e2072e06148937103818a32449b881dcc10a0a55c40e0e0db8a12e2076f06082917
  | 7, 1, 0 => 0x207036e6c2b081d885052655c40e0e4010a0ae207070628d9970020707062943081c40182143dc0081c1c18f22c0040e0a4499561038383c4148b881c0c16e1415c0121c0c10a1ec2020314148937002070314751b081c401821245c0081c1c18a94c4870305885057
  | 7, 1, 1 => 0x2070304287b08080f3020a45c40ede0c50526e2070706148ab7103af8304287b881c1c18a3a8dc40e0e0f98a0ae207036f4429171080182c4282b921c1c1820a45c40ebe0c10522e20703f208505710381821e9c8b881c0c10a1e45c00c080c10522c0040406282936
  | 7, 1, 2 => 0x20702149cab081dd01821415c40e581c18522e0040e0628ca36103838304248b80243818a0a4d840e0428c912ae20203043c2917103838314748b881c0c10a338dc0081c0c10a44c2070706dcd857103818a36151b921c0c505224dc40e078010a0ae2072e06085277
  | 7, 1, 3 => 0x103818215171b921c0f3020a45c40404282912ae2070314248937103bd0304293b881cb81821519c40e5c0c10a8ae2072a060853a710381b704293b881ca81823615c40e0e0c10a1ee2022e06085057103880314149bf524381820a45c40b080c10522e2070304282ab7
  | 7, 1, 4 => 0x1038383146c4b881d9c1821e45c90e5c0c10a0ae0040e0609d11610381821417e388080db821415c40e06085760ae48703043c2917103838314651b80101010a0a55840e060850584e2073704148957103960304282b881c0fd821415c40ea2085052ae207036e0853b7
  | 7, 1, 5 => 0x10381fd04293b881c0db825045c008080c10f22c202070628291700487021414ab08080c1620a45c468080c10a0ae20703a2087917103b68314151b881c0c10a0bddc40e079810a1ee0040e06085396002070706293b121c085052255c40e0e0c5059ae207070628c917
  | 7, 1, 6 => 0xd44870304282b80103818a128d840e060851b3ae2070706085397103810a1244ab881c1c18a0a69c40e062920546fa490e060850573c381b704282b8010103831415840e0608509c6e2070706dc2917103818a0a451b881c1c1d11415c40e541c18a94e487036e085057
  | 7, 1, 7 => 0x103838314251b8024383831415840e0e4010522e207036e0ac8571038803043c8ba91c0c10a0b8dc40e060850fc8e0090e0608791610381821417f3921c1c18a0a45c90e060b10522ea472e06085057002070332449b081ca81820a45c40ece0c29126e20703050c5057
  | 7, 1, 8 => 0x207030428db67
  | 8, 0, 0 => 0x103b6e706085058103952e0608505810381b704282c980020703c4282937103b7e706085058000040e061489360020766042829570020703042ac8570020703e60850571039703cc085058000040e0e0c5096002072e060853a7000040e06087916002070706282917002070305882917002076d0e0c5057
  | 8, 0, 1 => 0x207036e0829170020702c428295710383830428d8580020703a2085057000040e0414895600202030428291710381d104282918103970305885058000040e06085276002072e0608291710395036e08505800207030428c91700207030428d857002070707985057103b383042829180020707060851d7
  | 8, 0, 2 => 0x2070304284917000040e14149956002070707885057002071006085057000040e0e0c2916002076d06085057002070304282a37000090e06085056103880304282918002072e06282937004870304282917002076f06085057002072a0e0c505700207070608519710381b705885058000040406085056
  | 8, 0, 3 => 0x20703042878570000404060829160020703a2082917103b38304282e181038182143c2918000040e0608c91600207670608291710381e60428291800207370428295710397036e085058002070706085097103838304282918103970304282e38103b68706085058103838304282a3810381f305885058
  | 8, 0, 4 => 0x40e060850f6000040e060849161039507060850580020703042879171038182c4282918002071006082917000040e0628c936002072a06085057002070304282e47000090e0608291600207670628293710381f36e085058103b78305885058002070706dc505700207036e085287002070304282c97
  | 8, 0, 5 => 0x20703043c2917103970304282918000040e0e0c51960020703cc08291700207070628d857000040e06284936103b7ae0608505800207036e085197002070314148937103b3836e085058000040e0428c956000040e0e0c51d6103838305885058002070706082917002072e06085197002070304282e17
  | 8, 0, 6 => 0x2070706282a3700207036e0850971038182c4282e48000040e0428495610381b704282918000040e06282a36002070214148957002070304282e37103b383042ac858002072e06085097
  | 9, 0, 0 => 0x207036e08505700207021414ab081cb81821415c0081c0c50526c2070305885057002070304148b081c0f3021415c40e0e0c10a0ae0040e06085096103818214148b8010381821465840ece0c10a0ae0040e0e0c5056
  | 10, 0, 0 => 0x40e06085056
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfcdbf6df9b7ff27eac9a0055939812057e17f0afc116e33fff51b7ffeee12ff093c49e127f802b312cc96625e1c95ab26b93564e60d800c80e4019000300
  | 0, 1 => 0x57f97fcaff19ee3ffff0007ffe8812057fd4feaff998dbffffffffffffe36fffffc6dfffff84beac9ae4d59399ff00320390064006e03ffffff800110240
  | 0, 2 => 0x57e17f0afc110c3153651b2a6c67c9f0f6c3b61ed807fd55f85182bf04410c33b4cda676878dabffffffaa6d7624f54d946ca9b19803fd36f1b7a6dfe00f
  | 0, 3 => 0xffffffea9a5d893bffffff88491624a54c1760a98116233fff1127ffe8e12aa802b01500667240000000000000000a81e80f503ee91cea00ac0540199c90
  | 0, 4 => 0xa806803500e611c3fff0007ffe8812054d976ca9b19e23d5f95fcabf245bec0324092064800d82a03a01d407b8471fffc025fffa20497fff0037ffeaa123
  | 0, 5 => 0xffffffe0034c890feedff6fddbffffa57f97fcaff19ee3ff36fdb7e6dffc9f54d946ca9b19803ffffffffffffffffffffffe0894409151d84ec23b041b84
  | 0, 6 => 0xef6fbb7dedfe7fd40000c000000188054d976ca9b19e23c000000000001c90fffd469fffbb84bbffffffaa6d7624ff09bc4de137f802d5305d82a604588c
  | 0, 7 => 0x324392064806f83ffffff800510241a81e80f503ee91cfffffff80011024057f17f8afe11ee394e85f429d045b88a81a80d5036e904d5f95fcabf245bec
  | 0, 8 => 0xfffd46dfffbb84bea05a02d40bba47257e97f4afd116e355f85fc2bf045b8cab26b93564e67fc00c902481920036053b17d8a7619ee2b424d126849e600a
  | 0, 9 => 0xa802801500661043fff0027ffe8a12257fd4feaff998dbfffffffffff9e36af4dbc6de9b7f803d5f85fc2bf045b8c10904482120180280c90e4819201be0
  | 0, 10 => 0xf3b7cdbe76ff8dabfff0017ffe88121ffffffe0024489084ec1f609d807b8afbb5449f76bb84a95ff5ffabfe67befdcdb76db9b79f27fffffffffffba363
  | 0, 11 => 0xf7fbffdeff7fee3c004002000802002f093c49e127f802bffffffffff9836554d1468a9a1980380c80e4019001b80a322b91464666e001da0ed03b401b85
  | 0, 12 => 0xf7f3ff9efe7fee3b7fadfd6ff5e5f9dffff76dffffbf6fc006003000c220030448024089000017ff9ffcfff3ddffc080c0061018011c77fedff6ffde7f9f
  | 0, 13 => 0xfff7ffbffefffffbf30fd87e61ddc9cfffbffdfff7ffe7fff8ffc7ff1ddf9c08040021008011c3ffffffee6df7edffffffffe9b7f893ffff5ff7ffeefbaf
  | 0, 14 => 0x4002000800182ac8ae4559199f90ffffffeaff5def3ffffffffffffffffffefff7ffdff7ff79d8eec73b1f9b84cc5b32d98b78f25f312cc96625e1c95
  | 0, 15 => 0x2001000400001ec4fb27d89fe73d573751bae6e6647fef6bbb5ded7e7e57e25f12fc4bfe47acc4f327989f873d6acbae5d59799ff1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff03f81fe07ff003fc0fe07f81ffc00ffe3ff1ffc116e33fff09ffffe0100ff203d81e407fb003340cc06681e1c00ff03f81fe0004003fc0fe07f8001000
  | 0, 1 => 0xffffffffff916e3ffff0807ffe010000000000000000fc3fffffffffe0100ffffffffffffff03ffc0fe07f81ffff0ff03f81fe0116e03ffffff800000000
  | 0, 2 => 0xffe3ff1ffc00403003f01f807ffefff0dfc27e1bf804fffff8ffc7ff04580c32fccfe65f878fffffffff807e0000f00fc07e01f80003fcbff7ff97ffec0f
  | 0, 3 => 0xffffffe01c000033ffffff807e0000fff03f81fe0116003fff09ffffe0100fff03f81fe07ff00003f01f807e0000f001c00e003ee91cfffffffffffffc0f
  | 0, 4 => 0x6e91c3fff09ffffe0100fffffffffff91603ffffffffffe45bff00fc07e01f800ffc0000000001ba470fffc27ffff80403ffff083fffe01003
  | 0, 5 => 0xffffffe00380000ffc0fe07f81ffff0ffe3ff1ffc116e33ffffffffffffc0f0000000000000003fc0fe07f81ffff0ffffffe01f80003ffc0fe07f8045b80
  | 0, 6 => 0xff03f81fe07fffc3fc0fe07f8045800ff03f81fe01160000000000001feff0fffc271fff804033ffffff800000000f21fd8fe43ffb00fff8ffc7ff04580c
  | 0, 7 => 0xff03f81fe0116fc3ffffff800e0000300000000006e91c3ffffff807e0000fffffffffff916e3ffc0fe07f8045b8000000000006e9003ff8ffc7ff045bfc
  | 0, 8 => 0xfffc201fff8040000000000001ba470ffffffffff916e3ffffffffffe45b8ffffffffffffffffc0000000000003f0ff03f81fe0116e03c80f607901e4c00
  | 0, 9 => 0x6e9003fff083fffe0100300fc07e01f800ffffffffffffe0100ff203d81e407fb003fc0fe07f8045b8000fc07e01f80003ffffffffffe45bff
  | 0, 10 => 0xf203d81e407fbfc3fff083fffe01003ffffffe00380000ffffffffffe45b8fff00201fe0004003fffffffffe45bffcdff37f9bff8703ffffffffffe01003
  | 0, 11 => 0xfffffffffffffe3c007003800e00003f2ffdffe5fffb03ffffffffffe0100f00e007001c000033ff8ffc7ff045b8cff03f81fe07ffe03fffffffffe45b8f
  | 0, 12 => 0xffe3ff1ffc7ffe33ff8ffc7ff1e5f8cffff37fffff8703c007003800e0000300fc07e01f80003fff8ffc7ff1ffffc001c00e0038001cfffffffffffe5f8f
  | 0, 13 => 0xffe3ff1ffc7ffff3fc0fe07f81ffc00ffe3ff1ffc7ffe33ff8ffc7ff1fff8c00000000000001c3ffffffe6ffe1c0ffffffffe5fffb03ffffffffffe45b8f
  | 0, 14 => 0x1c00e0038001cffc0fe07f81fff80ffffffffff916e3fff8ffc7ff1ffffcffe3ff1ffc7ffff3fc0fe07f81fff80cd1f30f9a3f8700f37fcdfe6ffe1c0f
  | 0, 15 => 0x7003800e00003cd033019a07ef1c003f01f807e0007fff03f81fe07ffe03c80f607901fec70cd1f30f9a3f871cffc7fe3ff8fffff3
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 127 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 127 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 127 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 127 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 3
  | 6 => 987
  | 7 => 1978
  | 8 => 613
  | 9 => 35
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa2bc49e84763149029a699bf
  | 6, 0 => 0x1257b2d71238090c1212edd910bbc7a410b58a231091a10f1003e7950fb683c40f6b2c8f0f4aea010ee1ec2f0eccb7400ec0d6960e3b98390ddf36750dc001ce0db4f6d00d891f440d2d2e540d0d8fca0cccfa880cc02ae70cae0d710c3fe8600bf576830bb7f2590b733dba0b04352e0b02f98e0ae213d90a941f8309802f080973437d094b076b09333f5409213d85076aee61070bcdf005fcea2e05d1174305990d43049c95c20489251f04863c1c03fe10b5032e490f02e770c802e58f2b02911c0a028d918e026de4f4021284da021246c70169000d00d8b16700a645d300a0b27c00896328007eb388007afc3b0068a47a0062947d0014925100105c45
  | 6, 1 => 0x23f5173423a42b1a22edb87a22c1776822b87ca422ae957522a9e4b9225a76ca22571285223e57bf21f40ce021f0559321d7edd521b5791821a84b1b210eae60210c910b2037153c1ffcf6b01feed9c61fd8225d1f97a2cb1f9759a01e7df9bb1e0ab3391d85bd521d7e9edc1cdca4e31cd28fc61c9d6e1a1c7283ac1c35e2ee1bea85751b9e21181b78dd631aa6ca481a97ec0a1a8c31c31a59d46c1a29af211a1ef86719d0b1f41962bd94195c328318d3e071188826601790729317778a87174e6e95173fcca6173694bb16cb6dcc1678d0541658ec56165701d015f4aa1115a298ce14d95959144e251b14176500140cd7d1136140891344276f13067e22
  | 6, 2 => 0x3347b365331bed993311707a32fc7e7c32f45bef32a2966f32882cea326b5f4531b23ddd315af5bb307cd31a3072394f2fd7e33e2fbaf9b72fa064832f6091ad2f56ea4f2f48646c2f14dd212edbb3812eb6c1522e8bd0932e8b01f82e70df342e33740b2ddf8e2f2d88a0c02d27a7602d036d3d2cff26592cdff8702c7eb5032c1752a32c05f0502bfae2ea2bc2e3ff2b6a58a12b449a4c2b3f74302aa600f32a836b2f29fc633129e2fad629b9b9dd29b0dc7c294dafc528ddabcb28d890a5289e451d2838a0e327bd942f272258a426af0876269cb82926785904266da24a2664fa92263b7ae2261f5bd7261b9ea125ba605d248597c5245aff1323f98a09
  | 6, 3 => 0x45c7b9c945ba1d8d459a59574553d4144542974f4506308a4419386644141d4043cfd02243b3b11743a969654232f8084212d87e41fabde641d31abd41b3e59f41a92ee54103894f40aa334b404cc6b63ff527ff3feaec143fea2dc83fb817fa3f601a5d3f2f09543e58abd83e51f41f3e15ae2b3d79e45a3d6089e83cd5cb623ccc59643c394efb3bfb0e073b9446c33b4238233b3d39543b2619183b14f50e3ad816ec3ab35d913a842e223a151ed138c149ed387f642437db67d237d8fab537d03ef437cfb533377e5c103779061c372640c2371861b536dd82943655274434d246ce34546ec6344f53a033eeb11b33d88edc339bfdcf339958133381b392
  | 6, 4 => 0x55ae2da6557b785e555c7aa65514371e54e6a312546f0da5546dc32653bab69f53aefaaa5391b86c5336b8fd5317ee9052893af35261cd5d52561c035214af6c51f1be3350e44819508cbf0e50661d69504bd577504717cf501490da4fe858034fcc0b1b4f9348044f4b0c8e4deb31674ddaae274d5dbbb04d0d8a934cd672744cca7c9e4cabab4c4ca1b97e4ca174084c265fc54bbcfe6f4b8c9fbe4b7565ca4b5946bf4b110b494aac26554a85b65f4a6589714a181d14496494734947355048e58c7a48b6b09548a2bb10481af5714802432547fed66647e2fba247d9102947b0d43a4794b52f475143a2474fc305472bfc35470d0d914688dde54668f618
  | 6, 5 => 0x6794205c6778f39866c85b0b66ad06a5666c1eae665f6ad76641aca165b1ef5965953d1d65728722652b51a765263681650b29b264f01afc64e87706647461176440749a61d9cf5661d0eb416136b106612d715260c081b7602b50d25f427ecc5f3c4d2a5f16df6a5f038a135efac05f5eb484ae5ea3e5155e9ec4405e716ffd5da183575d763b625d700a055d6f028e5d68e0ed5d3edab75cb7917b5c9b72705c53195a5bf0e2135b9f049d5b5b8b7b5afa99d75af3a4955ae27f3f5aa40cbf5aa29fd45a9ba6f85a6a95ef59b788d859af2fc2599310b7592482b358bdbb6f58b945d6586fd86257f2381e57048dac56e66a305661a5b35627b54e55c0b7f8
  | 6, 6 => 0x7789f0e87720ead276e0fd8476c060257657cb5e7649e64c760cee1f75f2b59975a7e7e2751bacca74d8a36c74877c467486c5f67438a7db7431df457427288b73f5012373d8e21873d45e0d73cf42e773662400729d7c9f722798b971ae9d7571a1072f716f0b467164548c7076059770636afa6ee453ac6ec6174c6d98c1b16d91a89e6d80c7d46d51290c6d36bf876d350a016cbcbcb06c77e5ab6c6ab2556c1e7a566bc4397a6b5c0c8e6b38251d6b23e49e6ab6a0986a962b246a9587056a2c09ed6a206cae6a110f2369904ec969742fbe69531a25694fe0066882bb6b687c6f946845b804683054d1681ddbe968135aad67d59b0167d3572567bb5db4
  | 6, 7 => 0x89f99f2b89e0136289d6b631891d0d4588fcfe5588f5202688c5b79a8888c9e7883db463881ae44f87754add871885768712b6d986beee8f8680830a8638ea65861ccb5a85d696b085a5e44085893b7484bd9508849708d5848ea6c0847bb0f284689b4d83b90ca08373aa1f833088ac831469a182f8d07c82e30de48237a15f821cf3048203e7a681aa086c8169c1c08155841080ade2308046b64d7f964a277f6bc41e7f3dbb337f147bfc7eed42a27e6d806c7e5a487b7dee6a707dab6c767c9539c27c93e28d7c7dc9d27c2cfebf7c2a65757bc87a0e7bc5829f7b7902c07b3832d67ab8ac9a7a997eb17a47474579a48bc37998894b78240e837812e35d
  | 6, 8 => 0x97e19414978e202a96fc2ba196c139cb967df8e0967355c0961c020595b85ca7959c81e3956a5a7b954e3b7094e3193a949a5b3393c08c4c9381400a936920fd9353df98934c35989311a7b393095e8692fd9fb492f588a892dd8f3792247bbe91ca495691547fea912e423490fdd2b990f8b79390e5b2b890e480f490e36d769071b241905d576890248d098f6d6be08f62b5268f346e288ef7338d8eda76f28ed6ae848e987ff28e8dc9388e63b98c8e13f7218e10b7768da6b6098da3b4098d19a09e8d181fe48d04aea08cfc00d98cd2801e8c58e2898c0b847c8bcc4db38ba2e74b8b3305c98b2733418b0f5a128aaeca3c8a5e7ead8a56cc9f8a25bb96
  | 6, 9 => 0xa87d74f6a8552d39a8403b3ba7eb3f77a7d83ee8a780414ba768b603a74f3042a74c96f8a6e3d100a672cc17a65a6459a5abbe5fa594cfe2a56920e7a5641dbfa52e65f8a51b9ffda48de683a45899e0a43c2b85a3b7a139a35168e4a3464006a334fe9fa2e16084a2cdbd5fa2274967a18f0c01a1708b40a12f1fa2a0f4fa30a0f03f3ea0d50a0ca09dbec3a03dde4da02907e99fce35ad9f8c79dc9f4ac7739f4667b09effb0359ef4993b9ed0dba69e8126029e0a2df69dce171b9d80f9859d4cce459d13f6189d0492cf9cddb22c9bbae7bd9b726d579b4de4509b3c76da9b1741f19af37bae9adf0a459a28005299f25dec9981fd7098e437ae9807703e
  | 6, 10 => 0xb6cf9edeb668badeb5fbb771b5e9db12b5d7622ab59a7126b58cdd66b57273e1b52dea87b4b8a672b461afb7b449cc67b4351023b431d2f6b42fd091b425a4efb3af79ccb39d4d71b36b759ab30fc1abb3021bf1b2c52d47b2c175fab2a1fd47b25b0c10b23ab6f9b219bac1b1bf0d4db112c2d2b0ef6a38b0c9d526b07f818ab001dbf4af86c427af164332aef03747aedc0db4aeb1faadaea0fbc5ae95dba2ae504498ae3adea3ade4d713adb731a7adad2648ad8b6c6cac798a61ac2af63eac251fbdac1fe41bab98e403ab556cbaab4ae430aad49ab5aab87baaaa94659eaa16038daa0c9f9baa068230a974a9e9a8fc3611a8c7c96ca8bcff48a8a1c46f
  | 6, 11 => 0xc66735e2c5cc699ec5a7ba48c4596798c3ea909bc3d48295c3c4a733c3c22312c37d8d2ec345d1f0c33637b6c2edf5adc2e99638c2d5330bc2953df6c25c6b42c2410287c1958743c12cb971c0e967dbc0d05c7dc0c020cbc060a091c025b034bfc9731ebf9d6d41bf89c7f4bf5a8d70bf540989bf34b63cbf289187bf1ddacdbed149e0be7c913bbe4baae3be4073e1be1fd137be15a683bdff3c05bcbc2b06bcb5ee88bbeebb1cbbe99ff6bb67b744bb3a4e15bb390764baa59d8fbaa30db9ba86540eba7642f1ba634d13ba04a7adb9d80097b94c8a33b93628a4b91592cfb89cfd0db8838ba5b84f0d46b8087ef1b77732b2b749d50ab72db5ffb725b20a
  | 6, 12 => 0xd81052e0d7fb60e2d7b3256cd70b3e70d6d9003bd6d3e515d6aea667d64003c8d54062fad52ed11ed507f127d4f50f34d4d6c5a4d4a0f089d436cf52d41e6794d413bf87d3fbf2d7d3901cf1d3315ec6d2b2bf4dd2355385d2060283d1ee4dc7d1ec7174d184be66d17399fcd1734113d131264ad0ea0eedd0cfa568d0cdefe2cfb01806cf6ae6fbcf352890cee881f9ced57ba7ced06081cebcaa6dceafbee2cd4fd068cd30c81acd2b50a0cca6c8e3cc7028e0cc657226cc2706adcc172bb3cc0cbf69cc0061bfcba93753cb8111c2cb4ae5bbcafbb001cad7f953ca4d68cec9247b41c911e78bc8a32b08c83b95c5c836279bc75e1204c6fcf5e4c6949eda
  | 6, 13 => 0xe8ad01efe7abe42de7a6d6ebe6ef03d2e6352adae5f2df5be5afe7d6e59b1a55e5857e96e557ea39e547a66be526d930e4f01c57e4e9102ee4b1d904e3bfbaace2e9cb02e2017376e1aac905e18aec61e17a128de11de8f4e112c699e0b33483e0b0c46fe0af0ee9e094a564e07e058be02607eedfdea742dfda47cddf520214de9f38f9de5dcc62de4c6a0fde12dc87ddde134add580b4fdd3bec44dd2cb9fedd1e109edc9034c5dc520633dc474f79dc07e931dc00339cdbec06a9dbca3db7db942984db5409aadb2c04c2db22d6c9daf4feafdad8f9dcdad1a625da2e87d5da1268cad9d12934d9b81dd6d968d263d95c6d8cd8d9632ad8621860d83bcf6b
  | 6, 14 => 0xf87201ebf84debdff7c00871f7a36eddf71c263cf6fa9de0f6814fadf65b4ab0f5fa2ad6f5ec7cddf5e027dff572ab53f5561474f5431030f539c78cf524d58ef4e37d7cf47971c7f3c4d88ef39d235ef322a728f31da400f23ba1bef23165d3f2003a50f1b05e43f1419069f13d3433f1045bc5f09ae6c5f0986daff08b8224f07bef95f068408ff05c27eaefc0c194efbba66eef8498c5ef2613cfeef6b418eeae8071ee8e904dee3c5afaee3860b9edf7648eeddac082edb36c6aed88b1e2ed5b6ecded1e90abeced3cb1ec2cabe2ebd9338eeb9cda82eb03f5d0eafe0066eaeba4a1ea97386dea4179b5e9d2dd78e92bf398e9216d88e91725d6e8f5fd1b
  | 6, 15 => 0xff1cec33ff0d80a2fefac24ffeeb9839fecc4913fe539049fde3ac73fdbbdf89fd578508fd0ce8b8fd0400cdfccfc973fcac0330fc9593f5fc02cecffb8694d5fafd2a54fae934cffa545f83fa16fc6af9b2867bf997bd61f91cb71bf8ee09e8f8eb81c3f88e20f6f87d7e56
  | 7, 0 => 0x7c3669907b8934507a1618d0798ef0d07493bb1071e8afe0712cede06c644d9069d9d160694c2350674bcee062c153d0620bd3c061d2a7705f81c9c05deb16905b2eac505706dad055450540550d4800544cdf60532d2370529ce7f0524aa2c050cdc2204fc4198047e8d15047d93b6046a52d90463370a044d2a61044067d10435ad8f0429c2fe040dd74d03a4def2039a82b7037c7fb60331cac60330158a03255ed002e770c802d338cd02ac9728028e484802531cb70229321f0214279f021284da01dc8fab01c75abc01a4b024018e690b016d7b8201271ba701189fc600851c91007eb3880068fd860063205700247070002127e6001528ba0013291c
  | 7, 1 => 0xfe6a8890fcf05c80fbcb5210f83d7b30f7d0cdf0f713d840efe0b3a0ed4fd100eb15efb0e8ac5720e62c7b30e4d53920e46a8a80e2d6bf20e0b84730dfc2c400df47cab0def65680ded9b600de5c3200de050250dc5d9140db9bef30daeef0b0d9a8f580d98f2ff0d4113960d11308e0d0bf7290ce919930c9e3f430c9069710c7e4ac30c7dfb360c76b2fc0c4ef20b0c3207be0c3025590c2ff16d0c26e5a30bb355150baab07b0b6fa0600b4b37440b14e3140acbc8520ab3f5760a75aa570a3a77c00a3643350a28d6d90a03957009bad19109ba7b6609a5fecf098807b80971ca1b08b794fb08a81f72086df8bb08165c6807e5086e07ce1bcb07c8d1c2
  | 7, 2 => 0x1751b7921747ce401702826616f86d1d16c4ecbb16619fab165f0cb7161328e015f4f61115f03c1c15e3d4b915e38e4f15d79409159b56a615653d68152b3c7114ec65cd14a63cdc149bd0a3149a4ea1148d3aeb146a4426145317e4144955d91430f722142837061425a526141f8fdd14197a1314061e1d140370d213fda56313b009e013a260fd138eec7e1388e1b0138641f21383ce791383c8c713602ce5134ffb8f1338b6661332ca0112e220cf1289117b1288b0461280a9ed1235f00a1218d9d311ffda5911ccceba11c9fc591182c6e9117527941158bc8d114ab62b113c00b61117f30010fafe6d10da45d1109959ad108dfb0010873aff106a547b
  | 7, 3 => 0x1d7f6e6c1d64beba1d1ff9bc1d0839f91d05ad701cf060ab1ceeaed11ca711891c9476741c92106b1c6686f61c6347031c198c1f1c166f5f1c02e4e51bf541bb1bf4b44a1be8573c1be6c5da1bdb1f341bd07d241bba40231bb8628c1b9eacf21b8f4bc21b5aa7ce1b28d2581b249c4c1b1a2c101b10f3781b01564c1ad088991acfc10e1acbd2a21ac9352a1ac2e9531aa077081a939d131a24482419ecd0ff19e4b47719c939fa19c8956c1990580c1967d050195664181954cdfe19324a8919112a66190ed4ca18e03e2118cd0d0118b26e2218aff3f918a064fc189eabce189a75c21862384b17e17fa417cd36ca17aaac9617a62952177afd461769b970
  | 7, 4 => 0x28b6c7212892c93528708577286f8452285367de285294d227c003a9272f43b82726dd4726d096f526ab2cfb268a6e68263b7ae226385dd626144d36260c68922571fe8225613c15255842f8252f532324f9dce224d5ba03249b166e24946f0f23fdfadc23efb985231e048e231562082313969e2310346722abddb32293a29222930b78227a492c226f3018225a76ca2223c7e6220099e7218a64562185dc3721701c68212bd5322118d8ca21125065210fb62720814bc4205f904a202ada341fec7aff1faa0aa01fa9b9161f7b83c01f53cc101f2f304f1f020d2d1ecad99b1eb80c511e9561b91e52b2131e3063461df5c4f81dec22431dd645d51daf8ff8
  | 7, 5 => 0x32681bf43260b7ac3233f9b83228d067321a0be231bdaf9d3197b5523196ee71318280633142eebf313082ac311656bb302f8f993027f2682ff39f242fd90f922f8a59b22f2a334b2f11aa292ee6a1a12ee11b4d2ecb96122ebf55622e7580902e4aff5f2e36b4d12e2cb24b2df55eaa2d81375d2d7eac952d4b63a22d272de02d0b08af2cfda1512ceb381e2cd48a3e2cbfb75d2c80f5442c51898f2c1701f52c002f4b2be357312bdf030a2bd487d02ba5e1162b8818f22b58942a2b375a3d2b32a9b92b2189222b18279c2aecf3e82ae3339f2ad101ba2a7f6c962a7126642a6a88422a06757b2984acd3296764912935e746291247ce28fe6c0c28f2496d
  | 7, 6 => 0x3a721d853a6d9d903a57ddc13a1fbb533a1a85c33a046aa13a009a2339f6081139a206c83964ff5d3909eeaf39027ef638f9f1d038c12eb93899fd593899b8e13865c14c38634519382d8f773816f1a838168c5937f723b837ec5dff37ca2b8337b29af4376a4f69374100aa372daeab36d0471c366d68c736595b003651a62f364c80133622fc1e35d968a535d8501e35d151bd35907712355ca9433551a029354b085c350e8fef350e8d4334ea9d8534dd031434d143a234aeaf2434aa393b34770d1b34647388344a616533f8bf9833e91eb233c8045833b2c29e33945ad233902a3e338b145732f45bef32d4864e32c69f3432c2068732aa86c432a2966f
  | 7, 7 => 0x41deef1b418491fc417ae7e741588a44415846d0413841894133469f412fdea8412418294117279440c9256840ba3bb340ad8b1d40aa334b4093cf9340811af040727651403960b73fea2dc83fbc80243faaa6243faa646c3f5fe1ad3f4b285f3efbbcfe3e9204e53e51fe3b3e4f23393e4004513e2424c43e1439d73e098a5f3dccbcab3da0e8c73d9603653d71fd593d530b143d4d45463cfa499c3cec2ddc3ca4f86c3c83af333c7eb0e93c5fea2a3c4249073c1d2ff03bd23dc43bbb8b303bb88a8e3bb02c833ba453603b8834553b6671ed3b4238233b2204c23ad8ad553ac456db3aa609363aa0f6463a99cd023a842e223a7c283e3a7a6f103a76391a
  | 7, 8 => 0x4b36c4a04b2fa7b24b2d2a544b2cafec4b2460544ae809a44a65bfe64a4d8f334a43d3284a35d8f64a0a94454a07ce4749c16cfa497e8ab74974e39648efca7f489ad1804886f03d48627bc4485a8312483be767481af57147ef23c547d9b37e47c9430c47bc81df47b0d43a473a6d92472fea2746f3f1d646f2aea746b17d45465917304653b437463324fb4627e0b8462698db45d63c9845bec02945b5ce964592b9b045745bca4561370c454332714512459e44efaef644d5ebfc44b0b53e448b58424488eff6445f21a6444e189143ff470e43f8662a43ce55d043b434ec43a70ae54366279842f3dc0d42e48510429bb670428beaf34266f78e4222f01b
  | 7, 9 => 0x53623069534612f9533d603a53272c7c530dd6955301c4ca52f219fd52c780f05277ab615271f78f525ccee852490eca520b52db5206b0a251d54e5151cea8ce51c75d8e513f899f51367eb950f4996050e99bcb50dee511509f8ca350836d98506e832d505919fb5047ce895028c2035008758d4fdc4c584fcc0b1b4fc4320d4fb750c94f6848214f5a6fd74f47ef4c4f24ab4d4ec129fe4eba17464eabf50f4e93c98c4e8393474e7331f84e5aaf8b4e3c11704df6cd324df64e9c4da171e74d945e0f4d8562b44d4c34e14d05e0e44ce69ba94cba213e4caa099a4c924deb4c7de44c4c74d9df4c3481e84c077a304bfbeabe4bed02054be15cf54b7565ca
  | 7, 10 => 0x5bae02ec5b9966485b7034a45b6106bd5b60eb4b5b4c7f215b200fcf5afb41155aca5d735a9cf1fb5a86b4fa5a43bca95a10c59a5a08d32459af2fc259a03a3d597b90ec5958e654594545ac592a4abf58d6e03358ce695558cb110658c2ef5958a7d39958a0de18585ccce358039e4a57e37e5757cdbfac57bd1bb1577dd5a257430edf57418df957106ce856f51c3656aa4a75567dc4be56711b3c56590b9556572be5563a591f55fd98a955eaa3655597e2a3558cb9c555825803557cecda557b785e555672e1553ebd9155073dee54dd936354cc551f548e179a5477e0bf54572357544656545431b23f542a9fec53d589f4539837aa537599615363e997
  | 7, 11 => 0x64e3ac1764d9641d64a6aa8e643e7359641c2353641272976405870c63e3603c63cfcafd63ccaf2163bbea6463b6fb176354dce7632afeaa63104ee562ddcc1362bc2e5c62a89ff7628c80ec6202dc1a61ef1f5f61c7627361b265a1616eb196616dfee361699021615be73e6136b10661233947610981d060ed4a4f60eba853609ba7106051f21a603a302e60222eeb601d50b9600403e25fe3180f5fdec53c5fd0e0a75fb9609a5f993e9e5f83829a5f16df6a5f13a1b05f043c6c5ec004205eb68c555e89062b5e7bfcba5e7a7b095e1f89135e18b3745db7a25f5d4b01ea5d2a124c5d16b9235ce708675c8704475c7c04cf5c52b42f5c4de8f15bbb23a8
  | 7, 12 => 0x6bd9db566bbc1cf26ba34c736ba0ff156b9ca6a46b7a5d706b77d9276b408f3a6b3017626b2e708c6aefe1a56aeaffb16ae8dddb6ad97ffd6aca05646ac987926ac5e7666a962b246a8d10a46a8a1f796a5f38936a3a5f1d6a38ec4f6a2f57eb6a161b4269f45ddb69c1909169bc6b2669904ec9697bee1b69742fbe69548d2468f036e668eeee2e68e2589968badc8d689eda76689305056889474f686021f668562498685576ae6842313067e8804967ac52be679e3ab867821bad676ae4a9673d759c6722ad0066f46f4766cab0a76699c46266759eef6658320f661bbe8c6616fde365faded865dd7ad3657bce9e657a0f446541ecd66527640a64e87706
  | 7, 13 => 0x74ebb28b74a2e501748985367480d247745b7d8973f5012373e5a4f873b7125c73b11193739d6ef27384b354732cb951732194cf73033dad72b3632372800926727f3775726581d4725c9f1572579b0d724243a3720d40d571d566ee71d3a0287175e5ba7162bd457147cec771448e3c70cd1cdf70c9baa87098f8c1709224a27086eda070827fab70821d927068b0c4706563f4704ef53a7045b5c47036c48e6fe4a1f76f658ee36f43ea976f1a97ad6ee55b736ec93c686e9f61156e7696f56e28915f6e0a48e06da404a86d8dd8eb6d8d1d356d51290c6d2896db6d1b550a6d0d50876cd1684b6cc833996c7abbc76c6b07056c6767be6c5a730c6bdc6d36
  | 7, 14 => 0x7dc78b817d9429127d8d73d27d87996f7d80ec7b7d2634b27d0c8cbb7cf4097c7ccb306a7ca027e27c9f7e7c7c48d9da7c3f68397ba3efb57b8acdea7b31925d7b28e4477b2108ee7b103aa87ae0b4217ac9b1e87abbaecc7aba2e2f7a9eb29b7a889f547a7ca15a7a20e58d7a0b0fd079f15f8f79c469a4798ccf517976ef16796641d9790cff89790a3d5178d8a0d378c6869578c27ce8788a7b697862d6897860e639780bf53677cbd18277c666a777a60b117777a78677261e62771e1c4176e3013076abcfae76a6eed2766eb71a7669dadc7629f688761c6d9e760ed9de7601dd5b760054df75c406ed7563c628755e163175346f6c7517258975098670
  | 7, 15 => 0x866c953e865fd91e86485c5286453eb98638ea65861a5c81860c2be686085f6f85d1b7bf85bf237e85a98f21858d52c28583b1c48577d8858568cd8f8515b8cd8507931584fb284784d931de8498b90a8455f695844c7c4284430e1384135e9583ff89a683e520dc8390af9b83324e8f833088ac83240ce48320ada882c8163082b6236a828ac9e38263bf7c824c8c6882329e6b818013a78130b34b812efbb88119fa02810cd4e8810689118103242c80ea1d7680a9bb16806943d180184bef7fd5b0ca7f964a277f89bf0c7f7cb5047f79fff47f7439d97f6c93bd7f18940b7f05d58e7f020d067edfd0f47ecda75b7ec9c7b37e5eb0787e3008187e151cff
  | 7, 16 => 0x8f533e868f519c358f2f8aec8edfb5628ec451bd8e3280688e0d0afe8da3b4098da11cc88d9225708d7869e68d181fe48d10f3898d0b17a98cf0a16a8cbb13f68cb5433f8c9ed3b58c98d2ec8c9030668c839dfd8c7501948c58e2898c3afb688c29f8e18c0f8f5c8c0dd9d68c08a97a8c030e3a8bd60d088ba1dbf28b72b9708b66f8ce8b44606e8b33bd8c8b00f6bf8ac1d3288aa5b41d8aa2abe88a7a9db88a41daa18a1656d289fbcf4889f3be1789f2d53c8941ba968936b69388db8b0388b6d63c887bae828833f551879169e88786dcb987749ead8766f0a18766ecea875e584e875926028738fb498737715887200980871338d386bb989c866eb0a4
  | 7, 17 => 0x9553881e95384cc595225003950ffc1c950741449500b1f194e3c21494c22cfc94acc95294a11c32949c57809486a72a9476bea79445c9ec944227299437e56394129d719408ca479400e2b093b65796939c8143938b73e2938673f4936462b39353153f9350940a93384e8a9323bdfe9311a7b3930aaf1a92fe575092f9ae4292a93537928d162c9289fbce9274a528924e03329244de83924276379227ce5f91d3f18391aa43b591aa3e41919d20cb91248d7d911fadd9911c51379100688e90ffac5690eb9e8f90d96db890ca31ab90ae2800909647579061903f9045130b901bee029005dd9a8ff0a8ab8fdac9c18fcac2898f98755c8f8b65ae8f793280
  | 7, 18 => 0x9ed42a8b9ec9c6e39ea6e4d79e7b41be9e7461f29e6a3a109e4ff7719e2ffdbd9e28096e9e1354f19e00964e9df4f9a79db847829d3f16bb9cecb5349ce2885c9cd5fbe69c89e5a99c869c639c6d66999c5bac0c9c0945a09bab3d6d9b67e7479b53a29d9b52b2589b2c44b59b20b9ad9ab180269ab0844d9a7e25679a78a26b9a67f33799f25dec99724e8699357d9198f04ae198e6362d98dcf24c98b0bfec98a20661989a6e7d9861c14d9811ba8397fd596997fcb4ff97ed96e7977eaf29977cddc1977950e9974a88e2974a5a3996d0132196c71771967edfc8967c8c2e9662c0bd965c9589965248e595d47bb295b85ca795ac50fc959ee858956a5a7b
  | 7, 19 => 0xa6326c2ba60b524da5f87e3ba5f66f26a5ef21d7a5cc6a95a5c0e41ea59d0498a54213c6a5375be3a5295b17a4cbda4aa4b7b929a4ab5541a47fefc1a47147b8a4626ff5a4490adba40ffe6ba3f6d802a3ecebe3a3e8b818a3b71eeaa39c9fa5a3731f65a3625f11a334fe9fa32d150fa2f843d2a2e8982aa2dee76ea2c26954a27497a3a24ec56ea23d3a6aa2066a62a1c22db6a1778e08a15def42a154dc53a14b3eada1492d27a143ec0aa13530fba1310b61a11bb6aaa11a685fa10bf6fba10922f3a10849b1a0ba2447a098813da093d74aa06bbb55a059fd58a03a73baa028cb9ca01eb416a014be79a0086c999f55c7409f2debc79f1dec7a9f0c2405
  | 7, 20 => 0xaf3327ccaedcbf88aed8e7ccaeb1faadae463bb5ae43e66cadd854edadcd0e94ada685f3ad480b68ad1aed5fad09eef0ad06ab7eac8c31a1ac7a27b3ac5d7629ac3c2b85ac203c81abfc5aaaabdd7e75abdbb680ab8b7554ab7128a0ab6330daab20a736aaf860f8aad49ab5aab87baaaaadf602aa9ee687aa820f7faa6e8fe7aa6baa8baa63b232aa076f32a9ce7a41a9925c3da980e1fba977f993a9775949a9744f92a9629ffba9374e82a8fbccc2a888922ba84a90f6a82d86afa82101fba7ca4bdba7c25965a79c8e33a78974f5a76b4f4da768b603a76199bca759c07ea72e8ba0a7070867a699bdbfa6768364a66aaf8fa6602b3fa65af033a6375980
  | 7, 21 => 0xb75d2cebb749d50ab737b8cab735745cb72f4b60b72db5ffb6e6a261b6c4937ab6c40d75b6b0cc98b6a9b0c9b6622457b657f013b60faad9b5c4dd6bb5b461f1b58cdd66b5784485b574c2ceb57154edb52dea87b4c9c506b4abb72fb45aa15eb449b658b43a73b1b403b48eb3d08424b3c24a54b3842a74b37940e4b35d21d9b34fb490b34d471eb2e0ea4bb2df328bb2a90e3cb292ea5eb28f99edb274a0a9b259a2dbb256d604b2069b61b1c4b3a5b1b90588b194a214b1918fb0b1820aa1b167703cb13c8e04b130420cb12e5d69b12e1caeb0f3e942b0c8226bb09a0a08b04752d7b0443e12afedb434afb7d47aafacb969af6a54ceaf4456e2af35259b
  | 7, 22 => 0xbecb0aa5bea8a577be78817dbe766b2cbe65a8ebbe5a800dbe4929dbbe45ef81be3bf042be38c660be29d51fbdf12a3abd5d4066bd5c6ceabd40c60fbd197d31bcfc7cefbcf62306bcf03cf9bcd904bbbc831813bc5ae0bebc59e8a9bc08914dbbecc5edbbe8a43bbbd05983bbcf9297bbc6a8c7bbc3cf21bb7c85dabb6bf353bb5f66ffbb475f2cbb067030bae435a9bac6d6c8ba98f8e2ba5a223eba506113ba47a138ba301858b9cec865b9b21282b97b98a3b978f1bfb975a333b95bf854b95247afb93c22e9b9223513b8fa157bb8e7f6cdb8a485f2b8a2641cb82841cfb8111ef0b7fafb32b7dd4579b7d57de9b7a8fcb2b79ae05fb7869644b7630317
  | 7, 23 => 0xc78dca68c71fc81ac7190b10c6b0bde5c6a40ad0c69e7be3c69991a3c61b1e54c5c197f6c5a7ba48c54b9becc53b428bc524134fc51c6308c4f3c18dc4f17c22c4cf2a05c4cca2acc4b98e87c49e2c96c44c184fc4134879c406c3f6c400ef93c3bba153c3bb639cc38bd864c3638169c360deafc35cbd48c35a0575c3559500c2e7ba3dc2d81acec2c30cb1c27a1d96c24a6154c23b429cc1fec366c1e38e1bc1b1a64ec17f1d37c165695cc10c93d2c108c354c0e82d6ac0db1b10c0bcc3eec0a94172c0448186c0324461c025b034c011214ec00038b2bfc90f13bf6dea7dbf5270e8bf4b8b06bf309476bf1f1ad9bf06a4a6bee4b902bee03f94bed6e330
  | 7, 24 => 0xd06fa9abd0170cb9d008a737d00843b7cfed2907cfd9eaaccfcfe420cfcc3711cf8afa0bcf6ae6fbcf190985ceea398ccee27a34ced1b316cebed128ce8a9911ce6005dece4ad0efcdfbffc3cdfb0190cde49ad7cdd1d230cdb941b7cdb63d4ecd52d7cdcd46e2d5cd43454dcce6e03eccbf29a0ccbb9347cca0f096cc5e9a47cc3c99e2cc334abecbde152dcbbab2c0cbaa415bcb6aed69cb69ce5ecb5ca53dcb5012d4cb349801ca802be9ca4926caca38bcfdc9f8ee7ac9e8e892c98e47ffc97228f4c922c7d1c90b667ac8e2cba9c8bf4a13c8bad4eec89d7b8fc8833829c85246a6c84d79bec81ce6f4c7e9128dc7e4a5b2c7b9162ac7b5b44ec78f981c
  | 7, 25 => 0xd8d69c0bd8621860d7ad4458d79c5936d775cce2d74112a8d730eb34d72b6c0ed719f753d70b1f32d6e1b064d6ca8d5ed69f69c9d6841b82d6827ea1d5e43e48d5e245bed5d53820d595aed9d54af029d546cc03d541aa02d5220327d520732bd51fedbcd4fef663d4f2818ad4f0f799d4da1c51d4998accd484d17ed44455f0d43a869fd3ff0dd7d3dc70f3d3d3e2c2d3c82579d397cbacd394c8cad343337ed338bdb8d2b65212d2aba678d2a6e32cd28c47b6d27d8efbd278c520d257e8b9d23cd584d222218ed20f7cd6d209eb15d1cce4d6d1bac628d1ba769bd1598b03d10ff778d0ff11b1d0f46623d0ea0eedd0cfb19ad0b2fbe9d07fa50ed076dd05
  | 7, 26 => 0xe0b0c46fe0af0ee9e0a57a9ee04d6edde03bd2b0dffb111edfe154a0df99d6a4df6e211fdf0fc339df05f1e2deeb28edded551a2deb9eecfde9849e3de91cd35de8ede08de83b7ecde62cc22de4fcd98de07b9cade01615cddfe994cddea6151dddb82e6dd96d22cdd8b140bdd85edefdd580b4fdd32b8c1dd2c5403dd29ad5edd28cce4dd2587bbdcf61870dcc9e4eedcc2d6ebdcb7a023dc993ba3dc8e32f7dc0b8b92dc0825b4dbea5838dbcf7b96dbcb2692dba270bddb73afb5db0fe5b7dae684bfdab5fe11da7c49b4da4e3c2ada2e87d5d9e0ee8ed9c9b650d9c9159dd98f9349d982c8fbd95feaead95b6233d91a05bad9137c0cd8f58235d8ed43cd
  | 7, 27 => 0xe7abe42de79d5b38e78ddb80e7729b76e74840b9e71705cde70ef770e6e3c11ce6d3c175e6c8900fe6aaed47e6a67a04e6a10310e69551c9e68bce21e66a462de669c3c7e60e7e17e604fcffe5a19da1e59d96b3e5728106e5465ba0e542f83be518fb2ee51820dde4f0f9e8e4e9102ee4b2c0f1e4ae95b3e4a9c7bfe4a7316be4809db2e45e546ce4446696e4386609e437d42de41c46fee38f2d78e381f648e32f3b3ce3247725e30df211e2ba3832e2b96760e2a3a791e2844c98e2785dd5e259ea4de23a18e3e2017376e1fbad6ae1e47322e1d0d371e1ca8d02e1a70b6ce16fddd7e1560784e1410c7ae13a07ffe12a643fe0d17bb7e0cb2df4e0b7dd91
  | 7, 28 => 0xef95be8def7b03b8ef37a9a1ef335fc1ef311449ef2e9b0fef12d323ef0cfe70ef06b0adeeb4623aeeae09e7eea663e9eea09446ee7eeecbee459ecdee36c9a5ee343295ee28865dee138399edf34286edecc577edc1f2daed6c92d7ed105b43ecf958ccecdc5d87ecc4324cec83f7cfec834d24ec7c8a23ec3b58c1ec2ec555ec2af4d7ec14803febccdb32eb58a678eb07c3aceb03f5d0eae19ddceab44034ea982129ea901c00ea5d6b67ea4ae76aea414c5cea3d9d77e9f97dc1e9d791d3e9ccde17e9c4d5cfe9840b59e974286ae96b5b5ee964c3aee93d8c93e9060583e8f74890e8f4ce52e8e13f4fe89864f9e864106fe8336057e817cb7ce7e36776
  | 7, 29 => 0xf8677c43f84a8b11f8456696f833c14bf80539e8f7fd29cbf789ac30f7712f20f770d9f5f7568747f70046b0f6f0fbb0f6d430b7f6a9cb55f68bf541f67ab570f65860d7f61649e1f60d4914f5faaeabf5ed84a4f5e9689af5e5e62cf5dd3d9ff5dbf51af542c7dcf5373f08f4f34cebf4d60492f4cc96aaf48a3216f46a7c83f459523df42bd9dcf42435d0f3b8ae5ef3a8a818f396896af39639ddf3733036f2e2e158f2d7e5d1f2b8f010f2aa3685f2934075f264db82f21bf636f1e29650f1c0ad66f1be5d64f14f1966f1411580f1350785f0d31038f0c49457f0be3d76f09d6423f0857a5ff05e0487f03e948bf0296f4defc05e19efae6c75efa703a7
  | 7, 30 => 0xfffec726ffcbdc73ff92aea0ff7d1322ff58e3f3ff57afedff4c5aa3ff3d1588ff123350ff0402b5fef61445fe81a8acfe6faf54fe69f639fe236c5afe15900afe00d918fdf0164bfdd88395fd9fc07efd88ea39fd73a413fd6ada13fd682a30fcef1659fcecae0dfccebbc2fcc3aa8ffcbd4b15fc926e0dfc510e04fc3228fbfc02cecffbc7748afbc1bc8dfbafb367fba57992fb91db2efb8bed24fb88fb78fb2ad608fae934cffa9c076efa4b4fd4fa2bdd19fa28cdd3fa11d0d1f9b5e0ebf9b38880f9963cc4f9611aa0f955981ff9434665f92dd199f911b28ef8dbc959f8b07366f88e20f6
  | 8, 0 => 0x18bc18ae17c2485d17c02815178866951742223f172371541703b38d16ed244d169f5cd916629d121658ec56155b070714f312d414c25be7144456111439cce41435991e140ddc3213b478a213a260fd12fd05a512a036a6128177ed126f593f11f546a611c9fc59116093e1111d5c611106cdc710dfc44d10bcd6ce106602d20f970d4b0f1c517e0ecd7e060eccb7400e62c7b30de1f81f0db6ae630d2c2e290cf6d6570cd4669f0cd29d6b0bedd9ed0b8bbf6b0ae213d90a4a180909d69a710970372308c43e7d07a389060790ca2a07695452058c8cb804be9b5d0499b2c10451cc9a0426a541026f3bc2020fff7e01c0cf2f00f26ece003d46f1002f4827
  | 8, 1 => 0x352b3a5933c0c90033ac4949327c9e7a3265f79931c32ec331b30d7c315f0dca307f0a65307681d730452eee2fd3ed912f1583e82ee5f83b2ea7d59d2d7c3bfb2d6782ad2ccf19132c33b3742b5379482aa95048292e66d928f2496d2870704727a4a97827928aca26c74c0625e008592547379b24c639ab24ba3ed6249d63ef24923197248349f2241a19e723d4986c23a42b1a22af2a83220a9a9b22057900212bd53220bd10b4204508b51f97a2cb1f96edc61f505e561f28e87e1eb180c41d42c60e1d0c61251cdca4e31c7f660e1c75d1aa1c02e4e51b9b06e31ae554351a4426601a2efa0819e4b47719b15e681983ef5b196926bf193ae90618ed5c08
  | 8, 2 => 0x4cae6cf64c50a0f34bba97004b43cfa04a258bc54a0c99e049dfd619499102a148a30f48482cc71147fed66647e5621747aec13b475675db4749554c4716cec6470ecdb246bd3866464f440645d1eda1455fb1d044d38feb43cb072843a4cbbe4307780a42a809fe41cd32dd417604ab414c63494133469f40f62fdf3ff1a89f3fd89f2f3f643da43f521ef63ed6aa253eca17bc3eb72f933e0800243da3a9703d9f9c853d41059b3d084ce73cec2ddc3ce83b323cc117773c79d3023c5cd0913c394efb3bcc4b8e3b8834553ac228413a1aa6c239a4d20d387f64243818317e380b1a5e375c328c36aa1577368987d236209e153578c84e356a86a335672767
  | 8, 3 => 0x67103ec5664b1a33664a2e4d6616fde36608c41365962e4f655e0be16525ac4a64ede01564bb1a68644d15206438425e63ff7f4763d8096f633a6301630363cc62a89ff7620d6f8d61b0ce8d619f6a45618ad0a1608a602b5fecffb25f938c875f8e85275ed2ab605d6720f55d3edab75ce560465c6ed33a5c6c86d75b8a9b545a910ab55a24f22f5975055f58bcfd2356c6698056a658765656782a562852a05619d07f55a8d8d0557b785e5516b86d5514da2a54bb116253ebb6ee53d943355391b86c533d435d532b31af52c6dafb52b23514526f455b52652dd55164663951529dc450c1bb7d5046c4424fc5f4ae4f85907a4f4e6d214f1c75a54d2e4be9
  | 8, 4 => 0x861a5c8185db4289857f377784fccbd184d2c17584689b4d84135e9584013fe7836cb1a683490ab082fc9636824f20f6824ebd768128f3f381127705801c3ae37fbb0c1d7f2d59fd7e67abc27db0481d7c1b05047a98c0657a7938dc79ff8fe978e4f5a2773a3b4c76abcfae764d3db576374ac775a337077596bf2d759045d874e1c74f742c1b0372f58c2c7278be2071e3fb21719204c56f36b6b86f1f7e7a6ee55b736e160c566d6ed5cb6cd46e566c96dad26c7692176bf88c416bd02c766bbf6b7e6b3d020a6aeac5db6a866f276a20792e6a0e5a8069a97cd669904ec9690b0d39685bd80f67d35725679e3ab867360e8c6722ad006716b47367108e52
  | 8, 5 => 0x9d3b975e9bea8a5f9bca85189b8406529b4c7f429a8d182a9a7af97c99f9d8c399d4553f991cda3d98e639c898d247e098c8770b989ed46797de4ccf97a2ad889790a9e0966e67f0964fc4fc95d47bb295c8700795a70165956af0e495546bd09542aab194ffe11f94ea21509492ddb2938081be92f588a892bd460992a935379244de83923c7675913e368f911bcb6190dec3a29021fca58fdd4beb8faa1b9f8f6f46a38f0950aa8ed4acb68e4e9f738e349d828e3118c78dbf9f568d4f66ca8cac4f718c7501948c5ba5cf8c29f8e18b607f798b3305c98b1d15ca8ac1d328895198f18911bc2488f2ca4188c8f86087abe572868acfaf8646d6de861b4d85
  | 8, 6 => 0xb7794bf6b6e02c80b6b375dab5f481dbb5e0fc76b535655eb40dd47bb3eb29e3b3c7f7b0b2c52d47b275c1e6b25ec8e9b19e29acb1838f47b158ad0fb14a7c74b141b29ab13c8e04b110084db0b62913b0b06ff8b01efd54aff87daeaf359018af1d0a4eaf0a244eae08364cadf62d26adf473f8adb8d1c0ad1f9a1cac584a90aba7945fab8e1314aad49ab5aabb0592aa70fe3da99d0106a9536d8da906a98fa8fdcabba8f48ae1a7de7870a7420870a70cc526a61c3eeda5ef21d7a5dd0329a57263d1a54e664ba429100fa4072725a404d723a38fee89a304b735a2729855a14d2a6ca0c5688aa039bc459f574e1a9ee8568d9ec303e29e34edaf9dc6e867
  | 8, 7 => 0xcff609b7cf54f589cf352890cee4c42bcedaf033ce904c00ce63f497ce16f6e3ce00b9e2cca5cfb7cbd6d1cbcb78c448cb694c08ca5896e9ca1e5d15c9983151c98e47ffc93ee6dcc82a4e78c7fd48dcc7abb727c6ecb69bc6dc9e7ac66eb0c5c66c1ee5c634e73dc613a061c5ca4838c5af49adc52d073fc5164b1ec3827a75c2d474bfc242cba7c2157f87c11b76cfc08d2267c060a091c026c9e4c02126d4c016ba9bc00c52d3bfd6d0e9bfa320febf942fc8bed6e330bec4c482bebd2cbbbe769f18be2c3e52bd541193bd124211bcc844cbbc00f525bbec788ebab4727aba322c81ba2b822db9c192a0b940c30cb90cbe98b8db3bf4b806c79fb7f96484
  | 8, 8 => 0xec4713e2ec3c81d0eb7d2b56eb6b0ca8eb406b8feaac3b0bea5d6b67ea5d0618ea36d74ae9f914b3e9e3dfc4e9b88a37e9877a69e892c0b4e76e1fb8e7311744e72b167be6a45857e62388c3e5f93c5de5d6a3fde50d18f3e4ee680be47a7377e46085a1e3c8fa22e2760958e2182b15e1f09bdde1120fd1e0cb2df4e0b0bd65e042b81ddf1b03fddf0b1436de2570bcddce86eeddb2f137db7c6105db2c04c2dafd40e0dab6ff36da067d68da025fd3d7b87841d753c3f4d676da41d6363344d544585fd5053b33d4c65289d4b5a9d7d4a0f089d48d31c6d428db12d3ba0645d35f5289d358ca24d2c7c583d277431ed175aa0ed111535ad0bc3a17d0ab1f49
  | 8, 9 => 0xff123350febb539efe96364ffe7afba7fdf4a2a0fdbbdf89fc4e4806fbadfa39fa359d84f9392866f8efc2edf7af6be0f71c65bbf63e7977f4da989ff46969daf42e45c1f39ec08ff2f404dcf27fda76f26d989ff1dccc71f198da04f05ab396efdc7d24ef9984d3eeca28f2ee9b0dd6ee18b783edf6a642edacebaced88b1e2ed03ec8bec9f0221ec85e6b5ec663512ec4ae460
  | 9, 0 => 0xfe971ab2f9554771ee12c54de5f2c308c708d5a6c68acfd0c43bc065c0a94172c02871debc1d1430b40748eeb158ad0fb03b1c5fa4234630a0e187959437159c9311a7b38ff96af68302b3d669904ec96356820c5d017f514e31041e481af57146d9577144efaef6448b58423ef2c9303d084ce7358f846f242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x86406038c07284280460385324063040000c05101e50c9008c040000000004190180a3040022a03100d1544324c04000b18a4038520406301ca8800318080085210808008a80c4000005406202c018a0318086416104c0400200144040000002108000040310080015028808004200440000054062000000c0510246406038c10002000c404400180a3040000c05100e14c9018c07088a80c602580540a300
  | 1 => 0x820310046416104c10004a004400020180e3010c82c42982600c5028c07006480c602c9008063048c80c0718080006028808800b19260200000000030c82c649820000201880c000000c204580080e301208140718221454008c110a8a80c602d9214403012c0040318200816324c04320b192602c50180a304001aa011018004102880e32030146039432402304c010a07180904c9018c11922a0046020000000007
  | 2 => 0x100c05180e0149314c043203014602000180e2010aa2a0318201816324c10000100c4088510006301c010a0718210006028c04000101440000354062008a90a0318206406038c11926a80c609151000630464a2a03182000060288028aa01926080005406201000a80110121544324c04000b18a40800454022034280c07182000000000130a6080c602c9500853012080c05180c6416104c04002000c402020280e304
  | 3 => 0xca99220982054c9018c072a648826020021040200c010a0318232402018c06800b1926038520406304c028a64980800d5018808b00101460994314023040c82c62982454c9018c04004a00440400214062006a992031820011501881000428044074031485301628a8011820008510480c2a6280c60200058852030aa2a0318080002018800000000000c000180e2042000c071820180a038c0400010144041521406301
  | 4 => 0x6280c05180800c9018811922000c60859058c93040302c64980800c9018804004001440019058853012080c071808001501881000a010a401190180a30442a8864982500c9214c10000100c40585324023046c88205180854c9018c100c0501c60915314063044280407180d0016324c100001014407403248530142992031820000021440c040501c60380514c93048c9aa01181a1540324c0692a018a6031500806301
  | 5 => 0x800310045441018c04002a004400580080e3040102c6498232485008c04000b08240200000061008a804031820000a018800002000c408c9354063018c82c429820008100880f0a6080c60919058c5301001000510100040028803284280460994314023010c82c6298090515018c11322081c60200000021096a99203180d1416324c10320b08260945510c93042001407182000852108000042880400400180e301
  | 6 => 0x28042100454c9018c10000000c20d45500c93014c8820718221515018c100042100400c9150023046c8820518221402018c130a64880608000000000ac018a0318221440038c052a64882602d5500853042001407180c5440018c04000000420e85058c93016488003180c6416214c058a2a0046020000000000c01aa429821040a038c04008a80c405802140630100000030828000000840c826480c6038032406304
  | 7 => 0x100c0718221540324c10828a80c6031935406302a282c64980800162148040042900400c50080a3048c82c6298216416324c04000000000ad9214023040a90a0318265440018c10004201440085100063040002c42902614c9008c0400a090a406c9500853044a9922098216002018c058a8a80c608002040a2000100c051820008401880000a0092400c945406301628040318210016324c122a6280c602c921440301
  | 8 => 0x4299203180b1515018c062a4280c602c51000a3040002803100000850288000024880400d9214403040010003101314d5018c05924280460841054063040000000004614c9100c05aaa010a60200250062020010a01100000000184290a0301c6038035485301000820510031402018c042a6280c60800000000090010003100000950188018a2000c60885150023010002a0510016002028c04820b192608850080e304
  | 9 => 0x8203100800950188100000082204000008110000000050800014032481000a010a40200000401000002c2090210415018c04004a80c40540314853048a8820318221402018c04820301c60980524c5304628800518080081018800004a00c40041058c93016c90a01180b2485100c13006281460949500c530400280429018008120080d8a2000c602410180a3040008201101a1440038c110a0b192608c50080a301
  | 10 => 0x1aa42900800c1018810000501c4020000085102000004208000040028810000000c20200214022010010a07102000c900880400648804020000041100001924090080081018804000101440800254412010018a011008014031480400648824080031440201002886490080085018810000008020400058c12010000003081800c921480400a0192402001040a2040000005081800c91048040064880408000080e204
  | 11 => 0x1407102000001244000000100206003544120100182051020004102880400a29924020035441204000a801102000851008080000004204003140a2040018a0310200081038804006290a40200000841020010203101000c920481000a218240200510c920400004051008000203880400000142040021402204000004008000054008804006480440800104062040002c649008004002880400000822060030485204
  | 12 => 0x2c6090200000018410004288040800504c5204000820710080149314810006a9024080050085202001020310200095018804006288040800154022030018a031008009510481000a299240800504c9201001aa03102000c500881000001002040000081103000820710200040038810006490a408002144020100000428800008510480400a010a40800354852040002c64902000850188040000004200001000e201
  | 13 => 0x10a0110100041028808006288240200204062030028a60902000c5214810006290240200000041000012a011018000001841c002080c404003048520100182051008014430481000a29824020031441204002926290080085104810006080c402003148120400280629020008103881000a099240800504852040010a0310100085038804006a902402003140a2010000040881000d501880400a098a4020050485201
  | 14 => 0x4288200000038410000018a2080000085101000004088080000038404000008020800000021040000020080800000084040000014202000000a104000004088200000304404000018220800000c910100000628808000010441000001922080000041101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x40000
  | 6, 0 => 0x108803e1e0e870361a0c8602e160a8502612088401e0e06830160a048200e06028100602
  | 6, 1 => 0x1e0404a3b1d0e470371b0cc6a34198646431180bc5c2d160ac54291409c4c251208c3422
  | 6, 2 => 0x2b95822352a950a652289409e4e26930964a051249039239188a44219088237200fc7c3d
  | 6, 3 => 0xc8e4d06733020ca641e98cc45c1909cc2483017cbc592e9701e342d96832592c0ec1617
  | 6, 4 => 0x2a040827c259ecf4793c0a4ee763a9b8e873391c4346738084a46f0e9b8a06d361acd469
  | 6, 5 => 0x479a11c8d1a04c20174600d162045225108743215088341204da803f9f8fa36041c86e34
  | 6, 6 => 0x4f91852254f09d3a084d27060324da6932981a85d2e963da552893491d0e6374889c2090
  | 6, 7 => 0x392b8902a568f958ab3122468aa1e2a5501e53a98d0391299d4aa44728d44a108a80be95
  | 6, 8 => 0x686d7a684a9c578032b2d484bb0405d74b95c2dcda465b2d568b32e10564b14cac15e95
  | 6, 9 => 0x190d192c863b184eb336918b8c52ab10300861b0912c10384020c0099752c775faf95e72
  | 6, 10 => 0x640e46ed32587d366d40225a4543d059a2d0011f99e291bb3852250327100cd6632c68ca
  | 6, 11 => 0x4c2b856322409c9817122fd58ab12121b2d86b9546e615118832211e0c50a056b3543ed4
  | 6, 12 => 0x2eb20b836501757adc4d16d90101c9d8b276058d0ae1f1a0cdb6564d9514a076d1081661
  | 6, 13 => 0x448c852e572119c65771200dae17037ca4513714158ab26908c8106f0794e356e920c03d
  | 6, 14 => 0x623a89654139b43409749500634392fc98ae41b152a85402f55ee873b906e952a398f45b
  | 6, 15 => 0x32229e084779508c896107d9cee653b4349a65a9d36174c25052930f9d4cc17673b1baeb
  | 6, 16 => 0x36a4dea1e5a22542923b0794e6d7a3ccd0f2473c51aae2a03478100883d9a9e0b280fccf
  | 6, 17 => 0x643f066033418472b5539704e107d845c8ad243e83ef97c1041af71492c46ac55a51ecb0
  | 6, 18 => 0x2e314d0ce8202160ad6240e04113b40421002ebfd2c277f02d80347e844725452abd4208
  | 6, 19 => 0x861f8c50b0b1f86ecf244280c04402f21308101e57677652620ecb6127a0c27069b60ab7
  | 6, 20 => 0xd0a41c91242e1ecbf81c46210f0509c390e0daf4946862b20f818442018b0d42b202019
  | 6, 21 => 0xbc547114039b41691070cd8a2913828c248899202e542301c0d0701c48ccea0ba90f4c5
  | 6, 22 => 0x3b36136c48e020cd03582f4101e8dc68d1190e974b2404d15230b82e45cec3969c594068
  | 6, 23 => 0x2416d902590c80226e2d01594d33b200771f8f034d42318080323215090904f8eb343cb4
  | 6, 24 => 0x713083eea3a1ce4902332543523291bdc850819d9bc4e088310ac5139e644c531951b841
  | 6, 25 => 0x3f188c8c25e820a86973b38ce083c990b8cf3b89d6891079664a0a1026990295e85d8ace
  | 6, 26 => 0x4a150202361ae17e683d9d83cb48b9d996f3371299048940689c3602a20426708a864f26
  | 6, 27 => 0x8bc8232e1bb65492d5aa39f8a3960382e2a05226572a08a744036189040a163f4a4ec0d
  | 6, 28 => 0x2f92c22bd040aa612f5bb15900d67095449e042684ef7810d9843e1a89c3a1105afc406d
  | 6, 29 => 0x5f8618af77fa20113567921800a6037cfc629a4cc1eb884aa04a673ccc9367719a7a6230
  | 6, 30 => 0x3926ebf2405c0b0701ad446a29b02090c236adcda8436acc686d13c39cc4a
  | 7, 0 => 0x9c4e8234518d1112085c132874218d0680172626a7eb59f4f6793b4301d0d3a9cce0aab5
  | 7, 1 => 0xb8568f4baa54c4f520b81ea350a7d3a9a964d530694b1a52a9234a45068eb54b3152d46
  | 7, 2 => 0x4d535854e3726a6b5ba19dab556aca68d031ac55eacc54310534485c25aaa594d30aa04c
  | 7, 3 => 0xb31928b6564592c632b158571605fd7c684b260d29d50af104995d9c572ad491887c106d
  | 7, 4 => 0x375c2873a9c5bedc200fdb6b819b180c116c23130dd6bb5316d2119fcf6d1670d966bb3a
  | 7, 5 => 0x4d0dae9739f056a84c2cd8d704bb90d00e86b62d69958a6d657017430167f61a65c6c203
  | 7, 6 => 0x245b2c563b85aefc6e0ca180b4aa4df6f85c245dd2d63bd972f403bc842f177b1dda8b75
  | 7, 7 => 0xbbda80e86c1a1b058101d0ddf80368d2bb43bf9a15c190580c3f45a1d74ed79ae5952c20
  | 7, 8 => 0xc452ee6645ee1c0f57b5320c8595fdcd0d67c35168780370db0a89bd56aac17c251a9182
  | 7, 9 => 0x4f60cc98fc751d854ea8d9ac53a375a7038da563317593751d0d4dc554b13889f1d84ec2
  | 7, 10 => 0xc25f468c2bfe44dd599bd519163a2e06ccae0ce1eca86265eed26eab6412d471fd26c634
  | 7, 11 => 0x66e5327564d07d355a9fd30177a18d2f1e86265e02e0b0fae2a6c8c1d96f577c954714c5
  | 7, 12 => 0xab574b94e2a11b114aaab170f974365aea4843172cc1fba30a47585a854693b2e07f2a4c
  | 7, 13 => 0xc3e26ac0b6464d3cc2cce62769605daf0775c9d56fe31612e2c6963682cc817bbd550d85
  | 7, 14 => 0x30d40b974613218562c01c08c91c7e74161bc1ad6903419278dd812350738b81a66cb99a
  | 7, 15 => 0xcd72876a4f5973c86cead6b375c121b37754b1052d88b1e66e97f32066d596a6da53d7f
  | 7, 16 => 0xcf55a836385ceced62b94eafe27d006535471a0c70f7cabe3ac64c33192db9f0cd26d289
  | 7, 17 => 0xcd173c4cc7d0ef9780bd9f449ed08c6ab84436028b3b0c91863639c5e6b340c80648343
  | 7, 18 => 0xaecea813ed226b073f6168ef561b4ae30e1b9d1313454b4b0ae7809d9b56b83c0d8ebe03
  | 7, 19 => 0x4d64f02466153b3617bcda08d5a5c2580ec808da67154042e3198c4b5c4629ecdce89834
  | 7, 20 => 0x25922d7a49c2692d479fd04696bb3d5498171a6904f47d289e8ec80bcdeff50b1a5b2b42
  | 7, 21 => 0x260d17145aee069686a85aabb475c1042e4ca15040f4fa2d670b6b0fd6aaf974f5f58ba2
  | 7, 22 => 0x18db01165b6d429740a49310c911886c2391c468d7153614e97155b121b1203d31053da6
  | 7, 23 => 0xc09199b5720d92cd62c0932928661066ac19b91708217c9e5e9355059b9717513932cc0b
  | 7, 24 => 0xa1034ec9601e1c90342656ecb5ec18c40a911882c82484b3340610644e2ada7aa9049967
  | 7, 25 => 0xa10429343bd50b42c2c09327a176401f1b87a9165df65c8320b8b5b2ae2d04e0f9330059
  | 7, 26 => 0x9cd8e8b8213e6f03a4343080f955c2fefa89d4e5b0646431730a1f6407ed98003ea28349
  | 7, 27 => 0x6451862031a1b82baa32066ac1f24020dd87134ef1427c6516ee64aa92673899f1dac363
  | 7, 28 => 0x5c13b0b45b2d0e8a599de0ec76aadde68b38a1b0868efa19b50d56265170746236aecc96
  | 7, 29 => 0x9de748370c9e2697690b82c06176154c3384ae1928ec561633396a6162af86e9be835947
  | 7, 30 => 0x5e5890bdb151d9166c758ac7446405ea217c86059059d32180f93c01bb49639edad840b
  | 7, 31 => 0x345d707514d5aa813705e01da314b5d707add4ddef7a524531356bc1d8ac7820beb534c5
  | 7, 32 => 0x355072d8a01816ea5cae9671e96a530a846e5c278b817a8a19349636e4b4459ad612d338
  | 7, 33 => 0x1a2181610bfd575e963460b373bb34f35d56325b93c41b20669368ac8c483969d938b219
  | 7, 34 => 0x1881735a35c30b2c6eab3e90cbd64192cd9eaaa1b564cab1b8624c4ace3196943042e454
  | 7, 35 => 0xa8d06eac2431bb3a20b85e5716d5ace42ec8cf27b3e101900ead411a2e2ad430fa58dd69
  | 7, 36 => 0x2e2582ec8189327096c92e28d7f0bddeaa4bd851d357cd5041853d61172719e5ad057159
  | 7, 37 => 0xa1952aa5ca2d84c3634b05f1db2c8b0b3e1961636bf519e69345389dd0d7347d8866c420
  | 7, 38 => 0xdad7f47b3d28459145b9ed17369aaa68d170d958ec768d56b42f6aaf01f6696b186584b8
  | 7, 39 => 0xa3d3b71aeb5633009edb688dca1ac1d9718dd16c13d585c5076f6bdb269843413e03176b
  | 7, 40 => 0x1a6e53c31b95890d8ea2500838aae02e71405c106758eae85d844c4f5448c071b50a7461
  | 7, 41 => 0x1889d2cb826590823418ad4695fa5e0ad086cadac9807b1d6b44864d4fd91380fad5853a
  | 7, 42 => 0x4d57499adad25a760b5ade5853801d6c6349ad6028b8a1a10423490ba1b036ebe54935a6
  | 7, 43 => 0xce972ea4ca030aee365aa598b3a77932936905a243f61265919017a9a1964b85c3224e86
  | 7, 44 => 0x644f88d6c0421ad85ccda7ad431b70c421612353eacc22605e0d489c11aaac243067229a
  | 7, 45 => 0xbed54dc19b3d568143ba50c4076dd6cf077ba1d56e7649d08300862c8d2ab97a6e5b0f5d
  | 7, 46 => 0xadd152d53b2d534d41b4cf1f54fb2e489008bed24c94713932b34f0ca6a7975bb8237156
  | 7, 47 => 0xc8ae0061fb182d90c2d1b20dd6b0cd9571a501da6d36ad19b98539629321f91d7966873b
  | 7, 48 => 0x341baad9ddd9269580c5d129366ad308635d06e567d40ab9183ec23260a8d7a18b0ab15a
  | 7, 49 => 0x5d975a03b4e236783bbb0b10b801926c583368d2d5abb105cc96701de570c25c9bad3a6
  | 7, 50 => 0xaeda686661a634b98a6102f2b3d18daf235d4364c915f1900e880db2ae778179e4ed9017
  | 7, 51 => 0x322192d9dacd76cb90615489339c6218b286c1a1a961743556f096dee0744596165714b8
  | 7, 52 => 0x615506846611b82003a1a68694b4b50df538a311b0f4f18dd288312750ec6594f6059196
  | 7, 53 => 0x18906f1511a60cdd990cea6857f4d67817837d1337a6ec193099435c1070b565c1527a4c
  | 7, 54 => 0x8532aa4ca6b0ad69edd1993c6ea502d0d81a4e3e86179d932cb89080cb7c9e9c8d2b26e
  | 7, 55 => 0x4b4f18566645a96b56c96a0b8154f5a6c8969e308339e18b228d7fb0ea7004cc18828e34
  | 7, 56 => 0xa0e282fa6b1b0b5615c65303366a4ae28747c3e6cb217c56897091a7972c366c08d0a948
  | 7, 57 => 0xbe517715f0897348864d0c542911a2d6eb72beae42e07ae25a838bd9e190dbf2a26aa94c
  | 7, 58 => 0xb55506c86449731751376212d92a29db446d20a7af36a9dd0caa5ca2d76d341a3e02b96b
  | 7, 59 => 0xcb612d3633b6c84f8cac00eaac80187f3c1fd5d76a84c334ea7620c606584869d58d0dab
  | 7, 60 => 0x9c4ba86960fd058569af4ff1641aa5ac9886d56431819b99328e4603ae2c7a6b0d02b6b8
  | 7, 61 => 0x2ac4c4d58eb8312a01cb8645f844625c0cd2c2f7520d89f446c7de06431
  | 8, 0 => 0xace8f92345c56591c74370383c7e40d38f59e37138bc40cf0f859e646338354cf701919e
  | 8, 1 => 0x1006785cb9ef0346201a72c8d8ce067863c0e1f1f94c818d858559acdd6a9c3e3702b234
  | 8, 2 => 0xe3f17a5611a74185d16450f8bcee873c33c8acf3f99cee6cef99c95c71433750cf2b97c5
  | 8, 3 => 0xe8f433cc8e273391c3e98d38fcbe2f273dd1e90d2a93be606468864371393c4e1f1b89d3
  | 8, 4 => 0xe80d39fcbe108062c2e7f0f93491073b9fcc2367869c11021b89caac87f85c41887f8dc4
  | 8, 5 => 0xe767ba019e7f0191c4e77479ac8ae0d33dd3acf3783c9e1d2783d3e786591cae1e7b0f9e
  | 8, 6 => 0xe507f83c86474f8219cf7106834e0867a3d0235643286e311b90346473b0fd01a70869c4
  | 8, 7 => 0xe10d068c864712b3c6e7f286959e48679619acf183e34e270833d0e6f43881fe6d6783c7
  | 8, 8 => 0xe071f8bd2acf13a2465c71f87c7e770433c30cf0432341a703881fb4f039431e030ba359
  | 8, 9 => 0xc0f3869ca0c87e8fc96467b8fc6e4f2441c5e88d30fd36174b8634e53218434e3732c3d3
  | 8, 10 => 0x617190c1fe532397c01a0d393c4e9f1a7ac2ac8646959e08d3a431e7d67a1cce7b2385c5
  | 8, 11 => 0xace7b98c8bae33879e1a716b9c2e1e8f47c3e13238d9ee0cf703c11a11b959ee0f2d9031
  | 8, 12 => 0xe4679919e5c726b3611a742b3d0acf4287ce9ef0d0dcbe0f079c86e273791c4e17138819
  | 8, 13 => 0xe991ba3cf0cd6781cde87233dc40cf239dd2e14e2b219e772f3d47e0b238bc0acf0b3c46
  | 8, 14 => 0xe6707a5479c0678b9ee1f2f84316421b8834e2572b3c46472f89cc1a0d17159e7f238bc4
  | 8, 15 => 0xe87443ec8e4f4389cae4867a7cee37139fc4b4f4591d1e47378f49e0712b819c674fa01f
  | 8, 16 => 0x1a0d33dd1e9d6590c8e0f4869c7e9cf3a7cfe0cf033d1e9066c234e9733a3c4b4d0d85c5
  | 8, 17 => 0xe08d069c6e507c3234e7a1869c6e971b1846cf4f39e34e6f3869c3e270033cf61322b3c0
  | 8, 18 => 0xe4f06b219e5b233dc4e370287c1e0f439759acf088dce1a3233dcae6d1f83c7e986795c3
  | 8, 19 => 0xb81a7079b59
  | 9, 0 => 0x23118321f6407c3e466407c3e461a07c3e340f87c8c462311832340f8648c1f1a07c3e1f
  | 9, 1 => 0x1183e46
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 3 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 5 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 6 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 7 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 8 => checkCutEntry dom_46 roots_46 7 s ws hint
  | 9 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 10 => checkCutEntry dom_43 roots_43 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 18 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 18 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_288 : ∀ i, 288 ≤ i → i < 302 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 302 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288)))))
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
private theorem z7_384 : ∀ i, 384 ≤ i → i < 385 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 384 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 385 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 z7_384)))))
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
private theorem z8_96 : ∀ i, 96 ≤ i → i < 106 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 10 96 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 106 → Z 8 i = true := (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 13 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (9836855559863913487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [1, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128549__k11_aux

theorem PEqualNP.Outside.V_meta_128549__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9836855559863913487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9836855559863913487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128549__k11_aux.upper, PEqualNP.Outside.V_meta_128549__k11_aux.lower⟩
