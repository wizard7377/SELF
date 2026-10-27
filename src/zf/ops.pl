:- module(zf_ops, [ op(800, xfy, ⊢), op(800, xfy, ⊨),
                    op(190, xfx, ⇔),
                    op(189, xfy, ⇒),
                    op(188, xfy, ∨),
                    op(187, xfy, ∧),
                    op(186, fy, ¬),
                    op(170, xfx, ∈), op(170, xfx, ≡), op(170, xfx, ⊆),
                    op(170, xfx, ∉), op(170, xfx, ≢) ]).

% Agda's fixities, loosest first, between elab's `=>` (801) and `@` (150).
% `⊢` is tighter than `=>`, as Agda's `⊢` is tighter than `→`; `@` binds
% tighter than every connective, as application does in Agda.
